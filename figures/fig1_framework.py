"""Generate paper/figures/fig1_framework.pdf from standalone TikZ source."""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT_PDF = ROOT / "paper" / "figures" / "fig1_framework.pdf"

TEX_SOURCE = r"""\documentclass[10pt]{article}
\usepackage{times}
\usepackage{amsmath,amssymb}
\usepackage{xcolor}
\usepackage{tikz}
\usetikzlibrary{arrows.meta,shapes.geometric}
\pagestyle{empty}
\begin{document}
\setbox0=\hbox{%
    \def\figl{\fontsize{9}{11}\selectfont}%
    \def\figm{\fontsize{8}{9.6}\selectfont}%
    \def\figs{\fontsize{7}{8.4}\selectfont}%
    \begin{tikzpicture}[
      x=1cm,y=1cm,font=\figm,
      ttl/.style={anchor=base west,font=\figl\bfseries,inner sep=0pt},
      v/.style={circle,draw=black!65,line width=0.5pt,minimum size=0.42cm,inner sep=0pt,fill=white,font=\figs},
      q/.style={v,fill=blue!12,draw=blue!45!black},
      e/.style={-{Latex[length=1.4mm]},line width=0.55pt,draw=black!70},
      miss/.style={e,line width=1.2pt,draw=figbad},
      missbi/.style={{Latex[length=1.5mm]}-{Latex[length=1.5mm]},densely dashed,line width=1.2pt,draw=figbad},
      flow/.style={-{Latex[length=1.8mm]},line width=0.95pt,draw=black!65},
      lab/.style={font=\figs,text=black!75,inner sep=2pt},
      pt/.style={circle,inner sep=0pt,minimum size=4.5pt,fill=black!55},
      head/.style={anchor=base,font=\figl,text=figink,inner sep=0pt},
      badge/.style={circle,fill=black!65,text=white,font=\figs,minimum size=0.34cm,inner sep=0pt},
      newstar/.style={star,star points=5,star point ratio=2.3,inner sep=0pt,minimum size=11pt,draw=figgold!75!black,line width=0.4pt,line join=round,fill=figgold}
    ]
    \definecolor{fignew}{gray}{0.10}
    \definecolor{figtint}{gray}{0.945}
    \definecolor{figneutral}{gray}{0.86}
    \definecolor{figink}{gray}{0.15}
    \definecolor{figgold}{RGB}{240,180,30}
    \definecolor{figedge}{RGB}{0,98,155}
    \definecolor{figok}{RGB}{24,122,72}
    \definecolor{figbad}{RGB}{190,45,40}
    \def\yes(#1,#2){\draw[line width=1.5pt,draw=figok,line cap=round,line join=round] (#1-0.13,#2)--(#1-0.04,#2-0.11)--(#1+0.15,#2+0.13);}
    \def\no(#1,#2){\draw[line width=1.5pt,draw=figbad,line cap=round] (#1-0.11,#2-0.11)--(#1+0.11,#2+0.11) (#1-0.11,#2+0.11)--(#1+0.11,#2-0.11);}
    % ================= (a) existing procedures
    \node[ttl] at (0,7.25) {(a) Existing procedures do not}; \node[ttl] at (0,6.86) {\phantom{(a) }cover all identifying formulas};
    \begin{scope}[shift={(3.05,5.77)}]
     \node[q] (T) at (-1.0,0) {$T$}; \node[v] (A) at (0,0) {$A$}; \node[q] (Y) at (1.0,0) {$Y$}; \node[v] (B) at (0,0.62) {$B$};
     \draw[e] (T)--(A); \draw[e] (A)--(Y); \draw[e] (B)--(A);
    \end{scope}
    \node[lab,anchor=west,align=left] at (0,5.89) {assumed\\causal graph};
    \draw[draw=fignew!55,fill=figtint,line width=0.8pt,rounded corners=16pt] (0,3.0) rectangle (4.7,5.35);
    \node[text=figink] at (2.35,5.05) {all valid formulas for $P(y\mid\mathrm{do}(t))$};
    \draw[draw=black!30,fill=figneutral,line width=0.6pt,rounded corners=12pt] (0.22,3.2) rectangle (2.6,4.77);
    \node[text=black!75] at (1.41,4.48) {existing};
    \node[pt] at (0.75,4.07) {}; \node[anchor=west] at (0.85,4.07) {back-door};
    \node[pt] at (0.75,3.62) {}; \node[anchor=west] at (0.85,3.62) {front-door};
    \node[newstar] (new) at (3.0,4.05) {}; \node[anchor=west,text=fignew,font=\figm\itshape,align=left] at (3.18,4.05) {new\\formula};
    % ================= (b) why new formulas
    \node[ttl] at (5.15,7.25) {(b) Why we still need new formulas};
    \node[head] at (13.0,7.25) {More robust};
    \node[lab,anchor=base] at (13.0,6.91) {if one \textit{edge} was missed};
    \node[head] at (16.05,7.25) {Easier data};
    \node[lab,anchor=base] at (16.05,6.91) {$B$ and $Y$ jointly};
    \foreach \x/\n in {12.05/1,13.95/2}{
     \node[v] (B\n) at (\x,6.47) {$B$}; \node[q] (T\n) at (\x-0.68,5.85) {$T$}; \node[v] (A\n) at (\x,5.85) {$A$}; \node[q] (Y\n) at (\x+0.68,5.85) {$Y$};
     \draw[e] (T\n)--(A\n); \draw[e] (A\n)--(Y\n); \draw[e] (B\n)--(A\n);}
    \draw[missbi] (T1) to[bend right=40] (Y1);
    \draw[miss] (B2)--(T2);
    \draw[black!35,line width=0.5pt] (5.15,5.15)--(17.1,5.15);
    \node[anchor=west] at (5.2,4.8) {Back-door}; \node[anchor=west] at (6.9,4.8) {$\sum_b P(b)\,P(y\mid b,t)$};
    \no(12.05,4.8)\yes(13.95,4.8)
    \node[text=black!80] at (16.05,4.8) {required};
    \node[anchor=west] at (5.2,4.2) {Front-door}; \node[anchor=west] at (6.9,4.2) {$\sum_a P(a\mid t)\sum_{t'}P(t')\,P(y\mid a,t')$};
    \yes(12.05,4.2)\no(13.95,4.2)
    \node[text=black!80] at (16.05,4.2) {$B$ not used};
    \fill[figtint,rounded corners=3pt] (5.15,2.9) rectangle (17.1,3.85);
    \node[anchor=west,text=fignew,font=\figm\itshape] at (5.2,3.57) {New}; \node[anchor=west] at (5.87,3.57) {$\sum_{a,b}P(b)\,P(a\mid b,t)\sum_{t'}P(t'\mid b)\,P(y\mid a,t')$};
    \yes(12.05,3.38)\yes(13.95,3.38)
    \node[anchor=west,text=figink,font=\figm] at (5.87,3.15) {\textit{New insight:} one exact criterion covers both};
    \draw[draw=fignew,line width=0.8pt,-{Latex[length=1.6mm]}] ([yshift=-1pt]new.south) to[out=-70,in=180] (5.12,3.38);
    \node[text=fignew,font=\figm\itshape] at (16.05,3.38) {not required};
    % ================= (c) framework
    \node[ttl] at (0,2.42) {(c) How we find and verify such formulas};

    % Shared step frames and title baseline.
    \foreach \x/\w/\num/\titletext in {
      0/5.1/1/{Find a new valid formula},
      5.7/5.7/2/{Conjecture a validity criterion $\mathcal{C}_F$},
      12/5.1/3/{Prove the criterion in Lean~4}}{
      \begin{scope}[xshift=\x cm]
        \fill[figtint,rounded corners=4pt] (0,1.64) rectangle (\w,2.18);
        \fill[figtint] (0,1.64) rectangle (\w,1.84);
        \draw[fignew!20,line width=0.4pt] (0,1.64)--(\w,1.64);
        \draw[black!30,line width=0.7pt,rounded corners=4pt] (0,0.1) rectangle (\w,2.18);
        \node[head] (title) at (\w/2+0.24,1.82) {\strut\titletext};
        \node[badge] at ([xshift=-0.3cm]title.west |- 0,1.91) {\num};
      \end{scope}
    }
    \draw[flow] (5.15,1.14)--(5.65,1.14);
    \draw[flow] (11.45,1.14)--(11.95,1.14);

    % The starting graph and two single-edge changes, all at the same scale.
    \foreach \x/\id in {1.65/base,7.01/valid,9.72/invalid}{
      \begin{scope}[shift={(\x,0.64)},v/.append style={font=\figm}]
        \node[q] (\id T) at (-0.7,0) {$T$};
        \node[v] (\id A) at (0,0) {$A$};
        \node[q] (\id Y) at (0.7,0) {$Y$};
        \node[v] (\id B) at (0,0.6) {$B$};
        \draw[e] (\id T)--(\id A);
        \draw[e] (\id A)--(\id Y);
        \draw[e] (\id B)--(\id A);
      \end{scope}
    }
    \draw[flow,draw=fignew] (2.82,0.9)--(3.64,0.9);
    \node[draw=fignew,fill=figtint,rounded corners=3pt,line width=0.7pt,
          text=fignew,font=\figl,minimum size=0.68cm] at (4.17,0.9) {$F$};

    \draw[miss,draw=figedge] (validB)--(validT);
    \yes(7.97,1.05)
    \draw[miss] (invalidT) to[bend right=40] (invalidY);
    \no(10.68,1.05)
    \draw[flow,rounded corners=3pt] (10.8,0.1) -- (10.8,-0.28)
      -- node[lab,font=\figm,fill=white] {Refine with counterexamples} (6.3,-0.28)
      -- (6.3,0.1);

    \node[text=black!75] at (14.55,1.16) {For every graph $G$};
    \node[font=\figl] at (14.55,0.64)
      {$F\text{ valid on }G \Longleftrightarrow \mathcal{C}_F(G)$};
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
        tex_file = tmp_dir / "fig1_framework.tex"
        tex_file.write_text(TEX_SOURCE, encoding="utf-8")
        subprocess.run(
            [pdflatex, "-interaction=nonstopmode", "-halt-on-error", tex_file.name],
            cwd=tmp_dir,
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        shutil.copy2(tmp_dir / "fig1_framework.pdf", OUT_PDF)
    print(f"Wrote {OUT_PDF}")


if __name__ == "__main__":
    main()
