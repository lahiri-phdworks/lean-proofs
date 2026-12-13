# Sum of squares

[Illustrated proof (PDF)](SumOfSquares.pdf) · [LaTeX source](SumOfSquares.tex) · [Printed calculations](Walkthrough.txt)

A tower of square layers with sides 1, 2, 3 and 4 contains 30 blocks. For any natural number $n$, the total is

$$
1^2+2^2+\cdots+n^2=\frac{n(n+1)(2n+1)}6.
$$

## Follow the proof

1. [Layers.lean](SumOfSquares/Layers.lean) defines the stack recursively. The lemma `next_layer` shows that the numerator grows by six times the area of each new layer.
2. [SumOfSquares.lean](SumOfSquares.lean) proves `six_times` by induction. The theorem `sum_of_squares` then divides by six, with no rounding.
3. [Walkthrough.lean](Walkthrough.lean) compares the two counts and checks the 100-layer result.

## Run locally

From this directory with Elan installed, run

```sh
lake build
lake env lean Walkthrough.lean
```

This project uses Lean 4.36.0 with no external libraries. To rebuild the booklet, run `latexmk -pdf -outdir=/tmp/sum-of-squares SumOfSquares.tex`.
