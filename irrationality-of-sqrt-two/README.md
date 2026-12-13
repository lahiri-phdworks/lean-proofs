# Why the square root of two is irrational

Can a fraction give the exact diagonal of a unit square?

[Read the illustrated proof (SqrtTwo.pdf)](SqrtTwo.pdf) · [LaTeX source](SqrtTwo.tex) · [Worked examples](Walkthrough.txt)

The equation $a^2=2b^2$ forces both numbers to be even. Halving gives another solution with a smaller positive denominator, contradicting strong induction. This proves the integer formulation of the irrationality of $\sqrt{2}$.

## Reading order

1. Follow the calculations in [Walkthrough.lean](Walkthrough.lean).
2. Read the supporting lemmas in [Parity.lean](SqrtTwo/Parity.lean).
3. Read the final theorem `no_fraction` in [SqrtTwo.lean](SqrtTwo.lean).

## Run the proof

From this directory with Elan installed, run

```sh
lake build
lake env lean Walkthrough.lean
```

Lean 4.36.0 supplies all required libraries. The walkthrough prints the calculations and the axioms used by the proof. To rebuild the booklet, run `latexmk -pdf -outdir=/tmp/irrationality-of-sqrt-two SqrtTwo.tex`.
