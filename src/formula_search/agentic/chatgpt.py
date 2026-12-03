"""OpenAI Chat Completions provider."""

from .chat_completions import ChatCompletionsModel


class ChatGPT(ChatCompletionsModel):
    """Use an OpenAI API model that supports Chat Completions."""

    provider = "ChatGPT"
    endpoint = "https://api.openai.com/v1/chat/completions"
    model_env = "OPENAI_MODEL"
    default_model = "gpt-6.2-astra"
    key_env = "OPENAI_API_KEY"
    key_directory = "openai"
    max_tokens_field = "max_completion_tokens"
    # Reasoning models can require the server's default temperature.
    temperature = None
