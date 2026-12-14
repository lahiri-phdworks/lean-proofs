# Lean proofs

**[Learning Lean through Seven Proofs](LeanHandbook.pdf)** · [ACM Small LaTeX source](LeanHandbook.tex) · [BibTeX references](LeanHandbook.bib) · [Runnable exercises](LeanPractice.lean)

The 44-page handbook includes a [visual guide](LeanHandbook.pdf#page=2), worked examples from the original seven projects, and 19 references.

Run the exercises from this directory with `lean +leanprover/lean4:v4.36.0 LeanPractice.lean`. Rebuild the handbook with `latexmk -xelatex -bibtex LeanHandbook.tex`.

This repository contains fourteen independent Lean 4 projects. Each has its own
compiler version and Lake configuration. Run commands inside the project
you want to study.

| Project | Lean | Start here |
| --- | --- | --- |
| [Sum of cubes](sum-of-cubes/) | 4.36.0 | [Square borders (PDF)](sum-of-cubes/SumOfCubes.pdf) · [Worked examples](sum-of-cubes/Walkthrough.txt) |
| [Fibonacci identity](fibonacci-identity/) | 4.36.0 | [Cassini’s identity (PDF)](fibonacci-identity/FibonacciIdentity.pdf) · [Worked examples](fibonacci-identity/Walkthrough.txt) |
| [Irrationality of √2](irrationality-of-sqrt-two/) | 4.36.0 | [Infinite descent (PDF)](irrationality-of-sqrt-two/SqrtTwo.pdf) · [Worked examples](irrationality-of-sqrt-two/Walkthrough.txt) |
| [Sum of squares](sum-of-squares/) | 4.36.0 | [Square layers (PDF)](sum-of-squares/SumOfSquares.pdf) · [Worked examples](sum-of-squares/Walkthrough.txt) |
| [Triangle inequality](triangle-inequality/) | 4.36.0 | [Direct routes (PDF)](triangle-inequality/TriangleInequality.pdf) · [Worked examples](triangle-inequality/Walkthrough.txt) |
| [Probability and random walks](init-project/) | 4.36.0 | [Gambler's ruin (PDF)](init-project/GamblersRuin.pdf) · [Printed calculations](init-project/Walkthrough.txt) |
| [Infinite primes](infinite-primes/) | 4.36.0 | [Primes and arbitrarily long gaps (PDF)](infinite-primes/InfinitePrimes.pdf) · [Lean](infinite-primes/InfinitePrimes.lean) |
| [Missing corners](missing-corners/) | 4.36.0 | [Domino tilings (PDF)](missing-corners/MissingCorners.pdf) · [Lean](missing-corners/MissingCorners.lean) |
| [Two squares](two-squares/) | 4.36.0 | [Remainders and descent (PDF)](two-squares/TwoSquares.pdf) · [Lean](two-squares/TwoSquares.lean) |
| [N-Queens](n-queens/) | 4.36.0 | [Searching without duplicates (PDF)](n-queens/NQueens.pdf) · [Lean](n-queens/NQueens.lean) |
| [House Robber](house-robber/) | 4.36.0 | [Dynamic programming (PDF)](house-robber/HouseRobber.pdf) · [Lean](house-robber/HouseRobber.lean) |
| [Towers of Hanoi](towers-of-hanoi/) | 4.36.0 | [Minimum moves (PDF)](towers-of-hanoi/TowersOfHanoi.pdf) · [Lean](towers-of-hanoi/TowersOfHanoi.lean) |
| [Monty Hall](monty-hall/) | 4.36.0 | [Conditional probability (PDF)](monty-hall/MontyHall.pdf) · [Lean](monty-hall/MontyHall.lean) |
| [Riemann hypothesis](riemann-hypothesis/) | 4.37.0-rc1 | [Illustrated introduction](riemann-hypothesis/RiemannHypothesis.pdf) · [Reading guide (PDF)](riemann-hypothesis/LeanProofGuide.pdf) · [LaTeX source](riemann-hypothesis/LeanProofGuide.tex) |

## Five short proofs to start with

1. **Sum of cubes.** Arrange 1, 8, 27 and 64 blocks into a single square. Prove the pattern by induction.
2. **Fibonacci identity.** Find out why $5 \cdot 13 - 8^2 = 1$ but $8 \cdot 21 - 13^2 = -1$.
3. **Irrationality of √2.** Show that any exact fraction would force a smaller positive denominator.
4. **Sum of squares.** Count the blocks in a tower with 100 square layers using induction.
5. **Triangle inequality.** Compare a detour with the direct distance and derive $|x+y| \le |x|+|y|$ on the number line.

All five use Lean 4.36.0. The triangle project also needs Mathlib. Run `lake exe cache get` inside that folder before the first build. From the repository root, choose one folder and run the same two Lake commands inside it.

```sh
cd sum-of-cubes  # replace with your chosen folder
lake build
lake env lean Walkthrough.lean
```

## Three harder problems

* **Two squares.** A remainder test rules out 2027. Use descent to rule out 448 even though it passes that test.
* **Infinite primes.** Use a factorial to find a prime beyond any bound, then use the same factorial to construct long stretches without primes. Run `lake exe cache get` in `infinite-primes` before building.
* **Missing corners.** Prove that removing two squares from a chessboard leaves a tileable board exactly when the holes have opposite colors.

## Four puzzles with executable proofs

1. **Monty Hall.** Count the six equally likely outcomes, then change how the host breaks ties. Compare the overall chance of winning with the chance after a particular door opens.
2. **House Robber.** Find the largest total from nonadjacent houses in a row. Prove that a legal choice achieves it and every legal choice scores at most that much.
3. **N-Queens.** Enumerate every legal board exactly once. The walkthrough checks the count of 92 for eight queens, counting reflections and rotations separately.
4. **Towers of Hanoi.** Generate a legal transfer between distinct pegs and prove that every solution needs at least $2^n-1$ moves.

All four use Lean alone. Run the same Lake commands as for the short proofs above.

## Automated verification

[Verify Lean proofs](.github/workflows/lean.yml) runs on pushes, pull requests and manual dispatch. Each of the thirteen smaller projects builds with warnings treated as errors and runs its walkthrough. A separate job checks the handbook exercises. Each job checks the declarations listed by `#print axioms` and rejects unexpected axioms such as `sorryAx`. Reproduce a job from the repository root with `bash .github/check-lean.sh missing-corners` or `bash .github/check-lean.sh practice`.

For the large Riemann build, choose **Actions → Verify Lean proofs → Run workflow** and select the Riemann option. This job fetches Mathlib and Tau Ceti dependencies, builds the local sources needed by `Main`, and checks the five exported theorems for unexpected axioms, including `sorryAx`. The full build can exceed the default runner’s disk space or six-hour timeout. Set the repository variable `RIEMANN_RUNNER` to a larger Linux runner label if available.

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
