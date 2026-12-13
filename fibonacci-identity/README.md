# The Fibonacci gap

Why do neighboring Fibonacci numbers miss a perfect square by exactly one?

[Read the illustrated proof (FibonacciIdentity.pdf)](FibonacciIdentity.pdf) · [LaTeX source](FibonacciIdentity.tex) · [Worked examples](Walkthrough.txt)

Starting with $F_0=0$ and $F_1=1$, the difference $F_n F_{n+2}-F_{n+1}^2$ is always $1$ or $-1$. Sliding forward one position reverses its sign. This is Cassini’s identity.

## Reading order

1. Follow the calculations in [Walkthrough.lean](Walkthrough.lean).
2. Read the supporting lemmas in [Neighbors.lean](FibonacciIdentity/Neighbors.lean).
3. Read the final theorem `cassini` in [FibonacciIdentity.lean](FibonacciIdentity.lean).

## Run the proof

From this directory with Elan installed, run

```sh
lake build
lake env lean Walkthrough.lean
```

Lean 4.36.0 supplies all required libraries. The walkthrough prints the calculations and the axioms used by the proof. To rebuild the booklet, run `latexmk -pdf -outdir=/tmp/fibonacci-identity FibonacciIdentity.tex`.
