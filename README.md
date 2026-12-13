# Lean proofs

**[Learning Lean through Seven Proofs](LeanHandbook.pdf)** · [ACM Small LaTeX source](LeanHandbook.tex) · [Runnable exercises](LeanPractice.lean)

Run the exercises from this directory with `lean +leanprover/lean4:v4.36.0 LeanPractice.lean`. Rebuild the handbook with `latexmk -xelatex LeanHandbook.tex`.

This repository contains two independent Lean 4 projects. Each has its own
compiler version and Lake configuration. Run commands inside the project
you want to study.

| Project | Lean | Start here |
| --- | --- | --- |
| [Probability and random walks](init-project/) | 4.36.0 | [Gambler's ruin (PDF)](init-project/GamblersRuin.pdf) · [Printed calculations](init-project/Walkthrough.txt) |
| [Riemann hypothesis](riemann-hypothesis/) | 4.37.0-rc1 | [Reading guide (PDF)](riemann-hypothesis/LeanProofGuide.pdf) · [LaTeX source](riemann-hypothesis/LeanProofGuide.tex) |

## How long does a fair coin game last?

Start with three coins. Win or lose one coin on each toss and stop at zero
or ten. The expected number of tosses is **21**. The [finite game](init-project/InitProject/GamblersRuin.lean)
and [limit theorem](init-project/InitProject.lean) prove the general formula
$i(N-i)$ for every starting balance $0\le i\le N$.

With Elan and Lake installed, build the probability project from the repository root.

```sh
cd init-project
lake build
lake env lean Walkthrough.lean
```

## Reading the Riemann hypothesis formalization

Start with the [statements](riemann-hypothesis/src/Statements.lean), then
follow the [five exported results](riemann-hypothesis/src/Main.lean) through
the [mathematical reading guide](riemann-hypothesis/GUIDE.md).
The [attribution file](riemann-hypothesis/ATTRIBUTION.md) documents the sources.

From the repository root, restore matching compiled modules before building.

```sh
cd riemann-hypothesis
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

The last command lists the axioms used by each compiled result. See the
[cache instructions](riemann-hypothesis/CACHE.md) if downloads fail.
Building dependencies from source can take hours.
