# Can cubes make a square?

Why do 1, 8, 27 and 64 add up to exactly 100?

[Read the illustrated proof (SumOfCubes.pdf)](SumOfCubes.pdf) · [LaTeX source](SumOfCubes.tex) · [Worked examples](Walkthrough.txt)

Break solid cubes of sides 1 through $n$ into unit blocks. Their total is $(1+2+\cdots+n)^2$. The proof counts two strips and a corner every time the square grows.

## Reading order

1. Follow the calculations in [Walkthrough.lean](Walkthrough.lean).
2. Read the supporting lemmas in [Stacks.lean](SumOfCubes/Stacks.lean).
3. Read the final theorem `cubes_eq_square` in [SumOfCubes.lean](SumOfCubes.lean).

## Run the proof

From this directory with Elan installed, run

```sh
lake build
lake env lean Walkthrough.lean
```

Lean 4.36.0 supplies all required libraries. The walkthrough prints the calculations and the axioms used by the proof. To rebuild the booklet, run `latexmk -pdf -outdir=/tmp/sum-of-cubes SumOfCubes.tex`.
