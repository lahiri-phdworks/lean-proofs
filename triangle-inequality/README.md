# Triangle inequality

[Illustrated proof (PDF)](TriangleInequality.pdf) · [LaTeX source](TriangleInequality.tex) · [Printed calculations](Walkthrough.txt)

For any three points in the Euclidean plane, the straight-line distance satisfies

$$
AC \le AB + BC.
$$

For example, going three meters east and four north takes seven meters. A direct route takes five. Equality is possible when B lies on the segment from A to C.

## Follow the proof

1. [Lengths.lean](TriangleInequality/Lengths.lean) defines length using the real square root. The lemma `square_gap` expands a difference of squares into $(ad-bc)^2$. Its nonnegativity proves the dot-product bound.
2. [TriangleInequality.lean](TriangleInequality.lean) compares squared lengths. The theorem `direct_route` treats three arbitrary points. Setting the vertical coordinates to zero proves `absolute_triangle`, the inequality $|x+y|\le |x|+|y|$.
3. [Walkthrough.lean](Walkthrough.lean) checks lengths by squaring the proposed integer distances, then prints the results for three routes.

## Run locally

From this directory with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean Walkthrough.lean
```

This project pins Lean and Mathlib 4.36.0. The first command fetches precompiled dependencies for a fresh checkout. To rebuild the booklet, run `latexmk -pdf -outdir=/tmp/triangle-inequality TriangleInequality.tex`.
