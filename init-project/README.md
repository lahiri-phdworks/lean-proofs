# init-project

[Read the illustrated PDF](GamblersRuin.pdf) · [LaTeX source](GamblersRuin.tex) · [View the printed calculations](Walkthrough.txt)

## Gambler's ruin — how many tosses until the game ends?

Start with $i$ coins and choose a target $N$ with $0\le i\le N$.
Each independent fair toss adds one coin for heads or removes one for tails.
Stop as soon as you have zero coins or reach the target.

**The expected number of tosses is $i(N-i)$.** Starting with 3 coins and
aiming for 10 gives $3(10-3)=21$. That's an average over games. An individual
game might finish in three tosses or continue for hundreds.

### 1. Count only the first few tosses

Open [GamblersRuin.lean](InitProject/GamblersRuin.lean). The function
`duration N n i` computes $D_n(i)$, the expected number of tosses counted
when we stop counting after $n$ tosses. With no tosses available, the answer
is zero. At either endpoint the game has already ended. Otherwise,

$$
D_{n+1}(i)=1+\frac{D_n(i-1)+D_n(i+1)}{2}.
$$

The 1 counts the toss we just made. The two possible next balances are
equally likely. Lean uses `Rat` so that every finite average is exact.

Try $N=3$ starting at $i=1$. Tails ends the game. Heads moves to 2,
where the situation is the mirror image of starting at 1. So each extra
toss contributes half as much as the previous one.

| Cutoff | Expected tosses counted | Distance from 2 |
| ---: | ---: | ---: |
| 0 | 0 | 2 |
| 1 | 1 | 1 |
| 2 | 3/2 | 1/2 |
| 3 | 7/4 | 1/4 |
| 4 | 15/8 | 1/8 |

### 2. Find the formula

A candidate must equal zero at 0 and $N$. Try the product of the distances
to the two ends, $V(i)=i(N-i)=Ni-i^2$. Expanding both neighbors gives

$$
V(i-1)=V(i)-N+2i-1,\qquad V(i+1)=V(i)+N-2i-1.
$$

Their average is $V(i)-1$. Thus `one_step` proves that the candidate
satisfies the same one-toss rule. Its proof uses `exact_mod_cast` to
move an equality from natural numbers to rationals. The assumption $i>0$
matters because subtraction on natural numbers stops at zero.

### 3. Prove the cutoff error goes away

A formula that satisfies the rule still needs a proof that the finite
averages approach it. Write $G_n(i)=V(i)-D_n(i)$ for the missing time and
$C=N^2$. The theorem `cutoff_bound` proves three facts together by induction.

$$
D_n(i)\ge0,\qquad G_n(i)\ge0,\qquad (C+n)G_n(i)\le C V(i).
$$

At $n=0$ the last inequality is equality. At the endpoints all terms vanish.
For an interior balance, subtract the two one-toss rules. The two 1s cancel,
so the new gap is the average of the neighboring old gaps. Average the two
induction bounds and use the identity from step 2.

$$
(C+n)G_{n+1}(i)\le C\frac{V(i-1)+V(i+1)}2=C(V(i)-1).
$$

We need one more copy of the gap on the left. Since the duration is
nonnegative, $G_{n+1}(i)\le V(i)\le C$. Adding these inequalities gives

$$
(C+n+1)G_{n+1}(i)\le C(V(i)-1)+C=CV(i).
$$

This is why the proof keeps all three facts together. In Lean,
`induction n generalizing i` lets us use the induction hypothesis at both
neighboring balances. `omega` checks the balance bounds and `grind`
finishes the rational algebra after rewriting with `one_step`.

### 4. Remove the cutoff

Find `GamblersRuin.expected_duration` in [InitProject.lean](InitProject.lean).
It uses the project's existing `Converges` definition. For any rational
tolerance $ε>0$, choose a natural number $k>CV(i)/ε$. For every $n\ge k$,

$$
nG_n(i)\le(C+n)G_n(i)\le CV(i)<nε.
$$

Hence the gap is less than $ε$. This proves convergence to $i(N-i)$
even for the endpoint cases. The formal model defines the unbounded mean
through these cutoff expectations. It does not construct an infinite
probability space.

### Run the walkthrough

From this directory, run

```sh
lake build
lake env lean Walkthrough.lean
```

[Walkthrough.lean](Walkthrough.lean) prints the two-toss calculation, seven
cutoff averages, the product at each balance for target 4, an error bound
and the 21-toss example. It checks the last example in Lean and prints
the axioms of the general theorem. To save a fresh copy of the output,
run `lake env lean Walkthrough.lean > Walkthrough.txt`.

To rebuild the PDF with LaTeX, run
`latexmk -pdf -outdir=/tmp/ruin-book GamblersRuin.tex` and look in
`/tmp/ruin-book` for the result.
