"""Generate both paper figures with python -m figures."""

import shutil
import subprocess
import tempfile
from pathlib import Path

from . import fig1_framework, fig2_example


def draw(source: str, output: Path) -> None:
    output.parent.mkdir(parents=True, exist_ok=True)
    pdflatex = shutil.which("pdflatex") or "/Library/TeX/texbin/pdflatex"
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        tex_file = tmp_dir / "figure.tex"
        tex_file.write_text(source, encoding="utf-8")
        subprocess.run(
            [
                pdflatex,
                "-interaction=nonstopmode",
                "-halt-on-error",
                tex_file.name,
            ],
            cwd=tmp_dir,
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        shutil.copy2(tmp_dir / "figure.pdf", output)
    print(f"Wrote {output}")


if __name__ == "__main__":
    for figure in (fig1_framework, fig2_example):
        draw(figure.TEX_SOURCE, Path(figure.__file__).with_suffix(".pdf"))
