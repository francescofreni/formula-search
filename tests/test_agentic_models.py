"""Provider interchangeability, isolated credentials, and search integration."""

import io
import json
from copy import deepcopy
from email.message import Message
from unittest.mock import patch
from urllib.error import HTTPError

import pytest

from formula_search.agentic import (
    ChatGPT,
    Fireworks,
    IncompleteResponse,
    Model,
    OpenRouter,
    create_model,
)
from formula_search.agentic.best_first import run
from formula_search.agentic.best_first.selection import choose_move
from formula_search.agentic.problem import parse_problem

TRANSPORT = "formula_search.agentic.chat_completions."
PROVIDERS = [ChatGPT, Fireworks, OpenRouter]


def response(text="hello", reason="stop", **extra):
    return io.BytesIO(
        json.dumps(
            {
                "choices": [
                    {"finish_reason": reason, "message": {"content": text}}
                ],
                **extra,
            }
        ).encode()
    )


@pytest.mark.parametrize("provider", PROVIDERS)
def test_shared_plain_interface_and_optional_parameters(provider):
    model: Model = provider("test-model", api_key="test-secret")
    with patch(TRANSPORT + "urlopen", return_value=response()) as send:
        assert model.complete("An ordinary prompt, not JSON") == "hello"
    request = send.call_args.args[0]
    assert request.full_url == provider.endpoint
    assert request.get_header("Authorization") == "Bearer test-secret"
    expected = {
        "model": "test-model",
        "messages": [
            {"role": "user", "content": "An ordinary prompt, not JSON"}
        ],
    }
    if provider is not ChatGPT:
        expected["temperature"] = 0
    assert json.loads(request.data) == expected
    assert "test-secret" not in repr(model)


@pytest.mark.parametrize("provider", PROVIDERS)
def test_credentials_and_model_precedence_are_provider_specific(
    provider, monkeypatch, tmp_path
):
    monkeypatch.setenv(provider.model_env, "env-model")
    monkeypatch.setenv(provider.key_env, "env-key")
    key_file = tmp_path / ".config" / provider.key_directory / "api_key"
    key_file.parent.mkdir(parents=True)
    key_file.write_text("file-key\n")
    with patch(TRANSPORT + "Path.home", return_value=tmp_path):
        explicit = provider("explicit-model", api_key="explicit-key")
        assert explicit.model == "explicit-model"
        assert explicit._key == "explicit-key"
        assert provider().model == "env-model"
        assert provider()._key == "env-key"
        monkeypatch.delenv(provider.key_env)
        assert provider()._key == "file-key"
        key_file.unlink()
        # A different provider's credentials must never be used.
        other = OpenRouter if provider is Fireworks else Fireworks
        monkeypatch.setenv(other.key_env, "other-provider-key")
        with pytest.raises(ValueError, match=provider.key_env):
            provider()


@pytest.mark.parametrize("provider", PROVIDERS)
def test_explicit_reasoning_and_token_options(provider):
    model = provider(
        "test", api_key="key", reasoning_effort="low", max_tokens=123
    )
    with patch(TRANSPORT + "urlopen", return_value=response()) as send:
        model.complete("hello")
    payload = json.loads(send.call_args.args[0].data)
    if provider is ChatGPT:
        assert payload["max_completion_tokens"] == 123
        assert "max_tokens" not in payload
    else:
        assert payload["max_tokens"] == 123
    if provider is OpenRouter:
        assert payload["reasoning"] == {"effort": "low"}
        assert "reasoning_effort" not in payload
    else:
        assert payload["reasoning_effort"] == "low"
        assert "reasoning" not in payload


def test_openrouter_structured_format_is_not_mutated_or_silently_dropped():
    schema = {
        "type": "json_schema",
        "json_schema": {
            "name": "Example",
            "schema": {
                "type": "object",
                "properties": {"answer": {"type": "string"}},
                "required": ["answer"],
                "additionalProperties": False,
            },
        },
    }
    before = deepcopy(schema)
    with patch(TRANSPORT + "urlopen", return_value=response()) as send:
        OpenRouter("test", api_key="key").complete(
            "hello", response_format=schema
        )
    assert schema == before
    payload = json.loads(send.call_args.args[0].data)
    assert payload["provider"] == {"require_parameters": True}
    assert payload["response_format"]["json_schema"]["strict"] is True
    assert payload["response_format"]["json_schema"]["schema"] == (
        schema["json_schema"]["schema"]
    )


def test_openrouter_supports_json_object_format():
    with patch(TRANSPORT + "urlopen", return_value=response("{}")) as send:
        OpenRouter("test", api_key="key").complete(
            "hello", response_format={"type": "json_object"}
        )
    assert json.loads(send.call_args.args[0].data)["response_format"] == {
        "type": "json_object"
    }


@pytest.mark.parametrize("provider", PROVIDERS)
def test_providers_select_and_verify_best_first_moves(provider):
    graph, query = parse_problem("Z -> X; X -> Y", "p(Y | do(X))")

    def send(request, **kwargs):
        payload = json.loads(request.data)
        options = json.loads(payload["messages"][0]["content"])["options"]
        schema = payload["response_format"]["json_schema"]["schema"]
        assert schema["properties"]["move"]["enum"] == [
            o["id"] for o in options
        ]
        chosen = next(
            o
            for o in options
            if o.get("formula") == "p(Y | X)"
            or (o["rule"] == "base" and o["equivalent_query"] == "p(Y | X)")
        )
        return response(json.dumps({"move": chosen["id"]}))

    model = provider("test", api_key="key")
    with patch(TRANSPORT + "urlopen", side_effect=send) as http:
        result = run(graph, query, max_steps=2, model=model)
    assert http.call_count == 2
    assert result.verified_formulas == ["p(Y | X)"]


def test_custom_model_needs_no_provider_inheritance():
    class LocalModel:
        def complete(self, prompt, *, response_format=None):
            assert response_format["json_schema"]["name"] == "Move"
            return '{"move":7}'

    model: Model = LocalModel()
    assert choose_move(model, "Choose a move.", [7]) == 7


@pytest.mark.parametrize("provider", PROVIDERS)
@pytest.mark.parametrize(
    "text,reason", [("partial", "length"), ("", "stop"), (None, "error")]
)
def test_incomplete_answers_raise_shared_error(provider, text, reason):
    with patch(
        TRANSPORT + "urlopen",
        return_value=response(text, reason, usage=None),
    ):
        with pytest.raises(IncompleteResponse, match=provider.provider) as err:
            provider("test", api_key="secret").complete("hello")
    assert err.value.finish_reason == reason
    assert "secret" not in str(err.value)


def test_openrouter_malformed_response_is_a_response_error():
    with patch(
        TRANSPORT + "urlopen", return_value=io.BytesIO(b'{"choices":[]}')
    ):
        with pytest.raises(IncompleteResponse, match="malformed"):
            OpenRouter("test", api_key="key").complete("hello")


def test_openrouter_rate_limit_retries_identical_request():
    headers = Message()
    headers["Retry-After"] = "10"
    failure = HTTPError(OpenRouter.endpoint, 429, "rate limit", headers, None)
    events = []
    with (
        patch(
            TRANSPORT + "urlopen", side_effect=[failure, response()]
        ) as send,
        patch(TRANSPORT + "time.sleep") as sleep,
    ):
        assert (
            OpenRouter("test", api_key="key", on_retry=events.append).complete(
                "hello"
            )
            == "hello"
        )
    assert send.call_args_list[0].args[0] is send.call_args_list[1].args[0]
    sleep.assert_called_once_with(10.0)
    assert [event["event"] for event in events] == ["retry", "recovered"]


def test_chatgpt_default_model(monkeypatch):
    monkeypatch.delenv("OPENAI_MODEL", raising=False)
    assert create_model("chatgpt", api_key="key").model == "gpt-6.3-astra"


def test_factory_and_unknown_provider():
    assert isinstance(create_model("chatgpt", "test", api_key="key"), ChatGPT)
    assert isinstance(
        create_model("fireworks", "test", api_key="key"), Fireworks
    )
    assert isinstance(
        create_model("openrouter", "test", api_key="key"), OpenRouter
    )
    with pytest.raises(ValueError, match="Unknown model provider"):
        create_model("typo", "test", api_key="key")


@pytest.mark.parametrize(
    ("provider", "key_env", "endpoint"),
    [
        ("openrouter", "OPENROUTER_API_KEY", OpenRouter.endpoint),
        (
            "chatgpt",
            "OPENAI_API_KEY",
            "https://api.openai.com/v1/chat/completions",
        ),
    ],
)
def test_plain_cli_selects_provider(
    provider, key_env, endpoint, monkeypatch, capsys
):
    from formula_search.agentic.smoke_test import main

    monkeypatch.setenv(key_env, "test-key")
    with (
        patch(
            "sys.argv",
            [
                "smoke_test",
                "--provider",
                provider,
                "--model",
                "test",
                "Hi",
            ],
        ),
        patch(TRANSPORT + "urlopen", return_value=response("Hello!")) as send,
    ):
        main()
    assert capsys.readouterr().out.strip() == "Hello!"
    assert send.call_args.args[0].full_url == endpoint


def test_reasoning_budget_and_length_diagnostics() -> None:
    data = {
        "choices": [
            {
                "finish_reason": "length",
                "message": {
                    "content": None,
                    "reasoning_content": "private reasoning",
                },
            }
        ],
        "usage": {"completion_tokens": 8192},
    }
    with (
        patch(
            "formula_search.agentic.chat_completions.urlopen",
            return_value=io.BytesIO(json.dumps(data).encode()),
        ) as send,
        pytest.raises(ValueError) as error,
    ):
        Fireworks(
            "test-model",
            api_key="secret",
            max_tokens=8192,
            reasoning_effort="low",
        ).complete("Hello")
    payload = json.loads(send.call_args.args[0].data)
    assert payload["max_tokens"] == 8192
    assert payload["reasoning_effort"] == "low"
    assert "finish_reason='length'" in str(error.value)
    assert "completion_tokens=8192" in str(error.value)
    assert "Set a higher max_tokens on the model client" in str(error.value)
    assert "private reasoning" not in str(error.value)
    assert "secret" not in str(error.value)
