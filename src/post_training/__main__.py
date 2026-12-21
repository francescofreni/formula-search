"""Validate or run a configured Unsloth GRPO training experiment."""

import argparse
import json
from pathlib import Path

from . import TrainingConfig, train, validate


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path)
    parser.add_argument("--validate-only", action="store_true")
    args = parser.parse_args()
    config = TrainingConfig.from_file(args.config)
    if args.validate_only:
        print(json.dumps(validate(config), indent=2))
    else:
        result = train(config)
        print(f"Saved adapter and tokenizer: {result.adapter_dir}")


if __name__ == "__main__":
    main()
