"""Generate paper/figures/fig2_example.pdf from standalone TikZ source."""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT_PDF = ROOT / "paper" / "figures" / "fig2_example.pdf"

TEX_SOURCE = r"""\documentclass[10pt]{article}
\usepackage{times}
\usepackage{amsmath,amssymb}
\usepackage{xcolor}
\usepackage{tikz}
\usetikzlibrary{arrows.meta,positioning,calc}
\pagestyle{empty}
\begin{document}
\setbox0=\hbox{%
    \begin{tikzpicture}[
        x=1.0cm, y=0.95cm, font=\footnotesize,
        v/.style={circle, draw=black!70, line width=0.5pt, minimum size=0.55cm, inner sep=0pt},
        q/.style={v, fill=blue!12, draw=blue!45!black},
        e/.style={-{Latex[length=1.6mm]}, line width=0.5pt, draw=black!70},
        h/.style={{Latex[length=1.6mm]}-{Latex[length=1.6mm]}, dashed, line width=0.5pt, draw=black!70}
    ]
    \node[q] (T) at (0,0) {$T$};
    \node[q] (Y) at (2.4,0) {$Y$};
    \node[v] (A) at (0.4,1.3) {$A$};
    \node[v] (B) at (2.0,1.3) {$B$};
    \draw[e] (T) -- (A);
    \draw[e] (T) -- (Y);
    \draw[e] (B) -- (Y);
    \draw[h] (T) -- (B);
    \node at (1.2,-0.65) {Assumed graph};
    \node[q] (T2) at (4.2,0) {$T$};
    \node[q] (Y2) at (6.6,0) {$Y$};
    \node[v] (A2) at (4.6,1.3) {$A$};
    \node[v] (B2) at (6.2,1.3) {$B$};
    \draw[e] (T2) -- (A2);
    \draw[e] (T2) -- (Y2);
    \draw[e] (B2) -- (Y2);
    \draw[h] (T2) -- (B2);
    \draw[e, line width=1.1pt, draw=red!75!black] (A2) -- (B2);
    \node at (5.4,-0.65) {True graph};
    \end{tikzpicture}%
}%
\pdfpagewidth=\dimexpr\wd0+4pt\relax
\pdfpageheight=\dimexpr\ht0+\dp0+4pt\relax
\hoffset=-1in
\voffset=-1in
\oddsidemargin=2pt
\topmargin=2pt
\headheight=0pt
\headsep=0pt
\shipout\box0
\end{document}
"""


def find_pdflatex() -> str:
    env_path = os.environ.get("PATH", "")
    tinytex = str(Path.home() / ".TinyTeX" / "bin" / "x86_64-linux")
    search_path = f"{tinytex}:{env_path}"
    exe = shutil.which("pdflatex", path=search_path)
    if exe is None:
        raise FileNotFoundError("pdflatex not found in PATH or ~/.TinyTeX")
    return exe


def main() -> None:
    OUT_PDF.parent.mkdir(parents=True, exist_ok=True)
    pdflatex = find_pdflatex()
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        tex_file = tmp_dir / "fig2_example.tex"
        tex_file.write_text(TEX_SOURCE, encoding="utf-8")
        subprocess.run(
            [pdflatex, "-interaction=nonstopmode", "-halt-on-error", tex_file.name],
            cwd=tmp_dir,
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        shutil.copy2(tmp_dir / "fig2_example.pdf", OUT_PDF)
    print(f"Wrote {OUT_PDF}")


if __name__ == "__main__":
    main()
