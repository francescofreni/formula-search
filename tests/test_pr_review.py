"""Offline checks for the GitHub PR reviewer."""

import io
import json
import runpy
import subprocess
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / ".github/scripts/pr_review.py"


def test_review_sends_only_pr_changes_and_treats_them_as_data(
    tmp_path, monkeypatch, capsys
):
    def git(*args):
        return subprocess.check_output(["git", *args], text=True).strip()

    monkeypatch.chdir(tmp_path)
    git("init", "-qb", "main")
    git("config", "user.email", "ci@example.org")
    git("config", "user.name", "CI")
    git("commit", "--allow-empty", "-qm", "common ancestor")
    git("checkout", "-qb", "feature")
    Path("formula.py").write_text("raise RuntimeError('read as text')\n")
    Path(".env").write_text("must-stay-private")
    Path("blob").write_bytes(b"\0binary")
    git("add", ".")
    git("commit", "-qm", "propose formula")
    monkeypatch.setenv("HEAD_SHA", git("rev-parse", "HEAD"))
    git("checkout", "-q", "main")
    Path("base-only.txt").write_text("base-only content")
    git("add", ".")
    git("commit", "-qm", "base advances")
    monkeypatch.setenv("BASE_SHA", git("rev-parse", "HEAD"))
    monkeypatch.setenv("OPENAI_API_KEY", "test-key")
    monkeypatch.setenv("OPENAI_REVIEW_MODEL", "test-model")

    def fake_open(request, timeout):
        payload = json.loads(request.data)
        assert request.full_url == "https://api.openai.com/v1/responses"
        assert payload["model"] == "test-model" and not payload["store"]
        assert "raise RuntimeError" in payload["input"]
        for excluded in ("must-stay-private", "base-only content", "test-key"):
            assert excluded not in payload["input"]
        return io.BytesIO(
            json.dumps(
                {
                    "status": "completed",
                    "output": [
                        {
                            "type": "message",
                            "content": [
                                {
                                    "type": "output_text",
                                    "text": "Check <formula>.",
                                }
                            ],
                        }
                    ],
                }
            ).encode()
        )

    monkeypatch.setattr("urllib.request.urlopen", fake_open)
    runpy.run_path(str(SCRIPT), run_name="__main__")
    report = capsys.readouterr().out
    assert "Check &lt;formula&gt;." in report
    assert ".env</code> (credential file)" in report
    assert "blob</code> (binary file)" in report


def test_review_requires_a_key(monkeypatch):
    monkeypatch.delenv("OPENAI_API_KEY", raising=False)
    review = runpy.run_path(str(SCRIPT))["review"]
    with pytest.raises(SystemExit, match="OPENAI_API_KEY"):
        review(b"proposed change")


@pytest.mark.parametrize(
    ("reason", "text", "partial"),
    [
        ("max_output_tokens", "Check the adjustment set.", True),
        ("max_output_tokens", "", False),
        ("content_filter", "Unfinished text", False),
    ],
)
def test_incomplete_review(monkeypatch, capsys, reason, text, partial):
    monkeypatch.setenv("OPENAI_API_KEY", "test-key")
    monkeypatch.setenv("OPENAI_REVIEW_MODEL", "gpt-6.2-sol")

    def fake_open(request, timeout):
        assert json.loads(request.data)["max_output_tokens"] == 16_000
        payload = {
            "status": "incomplete",
            "incomplete_details": {"reason": reason},
            "usage": {
                "output_tokens": 16000,
                "output_tokens_details": {"reasoning_tokens": 15000},
            },
            "output": (
                [
                    {
                        "type": "message",
                        "content": [{"type": "output_text", "text": text}],
                    }
                ]
                if text
                else [{"type": "reasoning"}]
            ),
        }
        return io.BytesIO(json.dumps(payload).encode())

    monkeypatch.setattr("urllib.request.urlopen", fake_open)
    review = runpy.run_path(str(SCRIPT))["review"]
    if partial:
        result = review(b"diff")
        assert "PARTIAL REVIEW" in result and text in result
        diagnostic = capsys.readouterr().err
    else:
        with pytest.raises(SystemExit) as exc:
            review(b"diff")
        diagnostic = str(exc.value)
    assert f"reason={reason}" in diagnostic
    assert "output_tokens=16000, reasoning_tokens=15000" in diagnostic
