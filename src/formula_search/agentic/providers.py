"""Named provider construction for command-line and experiment configs."""

import os
from collections.abc import Callable
from typing import Any

from ..problem import PipelineInput, SearchMethod
from .chat_completions import ChatCompletionsModel
from .chatgpt import ChatGPT
from .codex import Codex, CodexOptions
from .fireworks import Fireworks
from .model import Model
from .openrouter import OpenRouter

DEFAULT_PROVIDER = "codex"
HTTP_PROVIDERS: dict[str, type[ChatCompletionsModel]] = {
    "chatgpt": ChatGPT,
    "fireworks": Fireworks,
    "openrouter": OpenRouter,
}
PROVIDERS: dict[str, type[ChatCompletionsModel] | type[Codex]] = {
    **HTTP_PROVIDERS,
    "codex": Codex,
}


def create_search_model(config: PipelineInput) -> Model:
    """Apply the search method's call budget and provider defaults."""
    if config.method == SearchMethod.ONE_STEP:
        return create_model(
            config.provider,
            model=config.model,
            reasoning_effort=config.reasoning or "medium",
            timeout=600 if config.reasoning == "xhigh" else 300,
            max_retries=0,
        )
    if config.method != SearchMethod.BEST_FIRST:
        raise ValueError(f"Expected an agentic method, got {config.method}")

    pace = config.provider == "chatgpt"
    return create_model(
        config.provider,
        model=config.model,
        reasoning_effort=config.reasoning,
        retry_rate_limits_only=pace,
        requests_per_minute=(
            float(os.getenv("FORMULA_SEARCH_OPENAI_RPM") or "2")
            if pace
            else None
        ),
    )


def create_model(
    provider: str | None = None,
    model: str | None = None,
    *,
    api_key: str | None = None,
    timeout: float = 300,
    max_retries: int | None = None,
    on_retry: Callable[[dict[str, Any]], None] | None = None,
    max_tokens: int | None = None,
    reasoning_effort: str | None = None,
    requests_per_minute: float | None = None,
    retry_rate_limits_only: bool = False,
    codex_options: CodexOptions | None = None,
) -> ChatCompletionsModel | Codex:
    """Default to Codex. HTTP providers require explicit selection."""
    if provider is None:
        provider = DEFAULT_PROVIDER
    if provider == "codex":
        if api_key is not None:
            raise ValueError("Codex uses ChatGPT sign-in, not an API key")
        if (
            max_tokens is not None
            or on_retry
            or requests_per_minute is not None
            or retry_rate_limits_only
        ):
            raise ValueError("Codex does not support HTTP provider options")
        return Codex(
            model,
            reasoning_effort=reasoning_effort,
            timeout=timeout,
            max_retries=max_retries if max_retries is not None else 0,
            **(codex_options or {}),
        )
    if codex_options is not None:
        raise ValueError("Codex options require the codex provider")
    if provider not in HTTP_PROVIDERS:
        raise ValueError(f"Unknown model provider: {provider!r}")
    return HTTP_PROVIDERS[provider](
        model,
        api_key=api_key,
        timeout=timeout,
        max_retries=max_retries if max_retries is not None else 5,
        requests_per_minute=requests_per_minute,
        retry_rate_limits_only=retry_rate_limits_only,
        on_retry=on_retry,
        max_tokens=max_tokens,
        reasoning_effort=reasoning_effort,
    )
