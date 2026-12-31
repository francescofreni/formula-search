"""Transport retries preserve requests and never retry invalid decisions."""

import io
import json
from email.message import Message
from unittest.mock import patch
from urllib.error import HTTPError

import pytest

from formula_search.agentic import ChatGPT, Fireworks
from formula_search.pipeline import PipelineInput, Problem, SearchMethod, run

MODULE = "formula_search.agentic.chat_completions."


def response(content="ok"):
    return io.BytesIO(
        json.dumps(
            {
                "choices": [
                    {"finish_reason": "stop", "message": {"content": content}}
                ]
            }
        ).encode()
    )


def http_error(code, retry_after=None):
    headers = Message()
    if retry_after is not None:
        headers["Retry-After"] = retry_after
    return HTTPError("https://example.com", code, "error", headers, None)


def test_retry_same_request_and_recover():
    events = []
    client = Fireworks("test", api_key="secret", on_retry=events.append)
    with (
        patch(
            MODULE + "urlopen", side_effect=[http_error(429, "20"), response()]
        ) as send,
        patch(MODULE + "time.sleep") as sleep,
    ):
        assert client.complete("prompt") == "ok"
    assert send.call_count == 2
    assert send.call_args_list[0].args[0] is send.call_args_list[1].args[0]
    assert send.call_args.kwargs["timeout"] == 300
    sleep.assert_called_once_with(20.0)
    assert [e["event"] for e in events] == ["retry", "recovered"]
    assert "secret" not in str(events)
    assert "prompt" not in str(events)


def test_timeout_exhausts_after_five_retries():
    events = []
    client = Fireworks("test", api_key="secret", on_retry=events.append)
    with (
        patch(MODULE + "urlopen", side_effect=TimeoutError) as send,
        patch(MODULE + "time.sleep") as sleep,
    ):
        with pytest.raises(TimeoutError):
            client.complete("prompt")
    assert send.call_count == 6
    assert sleep.call_count == 5
    assert events[-1]["event"] == "exhausted"
    for call, base in zip(
        sleep.call_args_list, [2, 4, 8, 16, 32], strict=True
    ):
        assert base <= call.args[0] <= base + 1


@pytest.mark.parametrize("code", [400, 401, 403, 404, 422])
def test_permanent_errors_do_not_retry(code):
    with (
        patch(MODULE + "urlopen", side_effect=http_error(code)) as send,
        patch(MODULE + "time.sleep") as sleep,
    ):
        with pytest.raises(HTTPError):
            Fireworks("test", api_key="secret").complete("prompt")
    assert send.call_count == 1
    sleep.assert_not_called()


@pytest.mark.parametrize(
    "header", ["Thu, 01 Jan 1970 00:02:00 GMT", "invalid"]
)
def test_server_error_retry_after_date_or_invalid(header):
    with (
        patch(
            MODULE + "urlopen",
            side_effect=[http_error(503, header), response()],
        ),
        patch(MODULE + "time.time", return_value=100),
        patch(MODULE + "time.sleep") as sleep,
    ):
        Fireworks("test", api_key="secret").complete("prompt")
    delay = sleep.call_args.args[0]
    assert delay == 20 if header.startswith("Thu") else 2 <= delay <= 3


def test_retries_can_be_disabled():
    with patch(MODULE + "urlopen", side_effect=TimeoutError) as send:
        with pytest.raises(TimeoutError):
            Fireworks("test", api_key="secret", max_retries=0).complete("p")
    assert send.call_count == 1


@pytest.mark.parametrize(
    "kwargs", [{"max_retries": -1}, {"timeout": 0}, {"timeout": float("inf")}]
)
def test_invalid_configuration(kwargs):
    with pytest.raises(ValueError):
        Fireworks("test", api_key="secret", **kwargs)


@pytest.mark.parametrize(
    "error",
    [
        {"code": "insufficient_quota"},
        {
            "code": "rate_limit_exceeded",
            "message": "Request too large for model",
        },
    ],
)
def test_permanent_openai_429_fails_on_first_attempt(error):
    failure = HTTPError(
        "https://example.com",
        429,
        "Too Many Requests",
        Message(),
        io.BytesIO(json.dumps({"error": error}).encode()),
    )
    with patch(MODULE + "urlopen", side_effect=failure) as send:
        with pytest.raises(HTTPError):
            ChatGPT(api_key="key", retry_rate_limits_only=True).complete("p")
    assert send.call_count == 1


def test_rate_limit_only_does_not_repeat_a_timeout():
    with patch(MODULE + "urlopen", side_effect=TimeoutError) as send:
        with pytest.raises(TimeoutError):
            ChatGPT(api_key="key", retry_rate_limits_only=True).complete("p")
    assert send.call_count == 1


def test_openai_workers_share_pacing_and_retry_after(tmp_path, monkeypatch):
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path))
    first = ChatGPT(api_key="key", max_retries=0, requests_per_minute=2)
    second = ChatGPT(
        api_key="key", retry_rate_limits_only=True, requests_per_minute=2
    )
    now = 100.0
    starts = []
    replies = iter(
        [http_error(429, "60"), http_error(429, "40"), response(), response()]
    )

    def send(*args, **kwargs):
        starts.append(now)
        reply = next(replies)
        if isinstance(reply, HTTPError):
            raise reply
        return reply

    def advance(seconds):
        nonlocal now
        now += seconds

    with (
        patch(MODULE + "urlopen", side_effect=send),
        patch(MODULE + "time.time", side_effect=lambda: now),
        patch(MODULE + "time.sleep", side_effect=advance),
    ):
        with pytest.raises(HTTPError):
            first.complete("p")
        assert second.complete("p") == "ok"
        assert first.complete("p") == "ok"
    assert starts == [100, 160, 200, 230]


@pytest.mark.parametrize("rpm, interval", [(None, 30.0), ("4", 15.0)])
def test_only_best_first_uses_rate_limit(tmp_path, monkeypatch, rpm, interval):
    monkeypatch.setenv("OPENAI_API_KEY", "test-key")
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path))
    if rpm is None:
        monkeypatch.delenv("FORMULA_SEARCH_OPENAI_RPM", raising=False)
    else:
        monkeypatch.setenv("FORMULA_SEARCH_OPENAI_RPM", rpm)
    problem = Problem.parse("X -> Y", "p(Y | do(X))")
    with (
        patch(MODULE + "RequestPacer.wait", autospec=True) as wait,
        patch(MODULE + "time.sleep") as sleep,
        patch(
            MODULE + "urlopen",
            side_effect=[
                http_error(429),
                http_error(429, "30"),
                response('{"move":1}'),
            ],
        ) as send,
    ):
        with pytest.raises(HTTPError):
            run(
                PipelineInput(
                    problem, SearchMethod.ONE_STEP, provider="chatgpt"
                )
            )
        assert send.call_count == 1
        assert not list(tmp_path.iterdir())
        wait.assert_not_called()
        sleep.assert_not_called()

        run(
            PipelineInput(
                problem,
                SearchMethod.BEST_FIRST,
                max_steps=1,
                provider="chatgpt",
            )
        )
        assert send.call_count == 3
        assert wait.call_count == 2
        assert wait.call_args.args[0].interval == interval
        sleep.assert_called_once_with(30.0)
