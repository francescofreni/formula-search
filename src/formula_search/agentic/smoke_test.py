"""Send one plain prompt through the selected provider."""

import argparse

from . import providers


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "prompt", nargs="?", default="Say hello in one short sentence."
    )
    parser.add_argument(
        "--provider",
        choices=providers.PROVIDERS,
        default=providers.DEFAULT_PROVIDER,
    )
    parser.add_argument(
        "--model", help="Model ID or provider model environment variable"
    )
    parser.add_argument("--max-tokens", type=int, default=None)
    args = parser.parse_args()
    print(
        providers.create_model(
            args.provider, args.model, max_tokens=args.max_tokens
        ).complete(args.prompt)
    )


if __name__ == "__main__":
    main()
