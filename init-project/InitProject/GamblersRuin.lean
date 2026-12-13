import Lean

/-!
# Expected duration of fair gambler's ruin

At each interior balance the next toss adds or removes one coin with equal
probability. Stop at zero or the target. We work with finite trees first,
so no step assumes that the unbounded game ends.
-/

namespace ProbBMC.GamblersRuin

/-- `duration N n i` counts at most n more tosses, starting at i coins.
The first pattern is an empty time budget. In the second, spend one toss
only if the balance is strictly between the two stopping points. The two
children each have n tosses left and receive equal weight. -/
def duration (target : Nat) : Nat → Nat → Rat
  | 0, _ => 0
  | n + 1, i =>
    if 0 < i ∧ i < target then
      1 + (duration target n (i - 1) + duration target n (i + 1)) / 2
    else 0

/-- Candidate mean from balance i. -/
def potential (target i : Nat) : Rat := (i : Rat) * (target - (i : Rat))

/-- The average remaining potential drops by exactly one at each live step. -/
theorem one_step (target i : Nat) (hi : 0 < i) :
    potential target i =
      1 + (potential target (i - 1) + potential target (i + 1)) / 2 := by
  -- Natural subtraction stops at zero. Here i is positive, so adding
  -- one back really does recover i, even after converting to fractions.
  have h : ((i - 1 : Nat) : Rat) + 1 = i := by
    exact_mod_cast Nat.sub_add_cancel hi
  unfold potential
  grind

/-- The missing expectation is nonnegative and shrinks at least as fast
as a constant divided by n. We multiply through to avoid division at n = 0. -/
theorem cutoff_bound (target n i : Nat) (hi : i ≤ target) :
    let v := potential target i
    let gap := v - duration target n i
    let c := (target : Rat) * target
    0 ≤ duration target n i ∧ 0 ≤ gap ∧ (c + n) * gap ≤ c * v := by
  -- Both factors of V(j) are between 0 and target.
  have bounds (j : Nat) (hj : j ≤ target) :
      0 ≤ potential target j ∧ potential target j ≤ (target : Rat) * target := by
    unfold potential
    have h := Rat.natCast_le_natCast.mpr hj
    have hj₀ : 0 ≤ (j : Rat) := by grind
    have h₁ := Rat.mul_nonneg hj₀ (show 0 ≤ (target : Rat) - j by grind)
    have h₂ := Rat.mul_nonneg hj₀ hj₀
    have h₃ := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ (target : Rat) by grind)
    grind
  -- Keep the balance variable free so the hypothesis works at BOTH neighbors.
  induction n generalizing i with
  | zero =>
    -- No tosses counted yet. The whole gap is V(i).
    have := bounds i hi
    simp only [duration]
    grind
  | succ n ih =>
    simp only [duration]
    split
    · rename_i live
      have left := ih (i - 1) (by omega)
      have right := ih (i + 1) (by omega)
      -- Subtract the duration rule from the potential rule. The two
      -- copies of 1 cancel, leaving the average of the old gaps.
      have step := one_step target i live.1
      have small := bounds i hi
      let next := 1 + (duration target n (i - 1) + duration target n (i + 1)) / 2
      let gap := potential target i - next
      let c := (target : Rat) * target
      have counted : 0 ≤ next := by unfold next; grind
      have missing : 0 ≤ gap := by unfold gap next; grind
      -- Average the two induction bounds. Each neighbor has coefficient c+n.
      have averaged : (c + n) * gap ≤ c * (potential target i - 1) := by
        unfold gap next c
        rw [step]
        grind
      -- To raise the coefficient to c+n+1 we need one extra gap.
      -- It costs at most c, exactly what the -1 above saved.
      have spare : gap ≤ c := by unfold gap c; grind
      refine ⟨counted, missing, ?_⟩
      change (c + ((n + 1 : Nat) : Rat)) * gap ≤ c * potential target i
      rw [Rat.natCast_add, Rat.natCast_ofNat]
      grind
    · -- A stopped game contributes zero, regardless of the cutoff.
      have : potential target i = 0 := by
        have : i = 0 ∨ i = target := by omega
        rcases this with rfl | rfl <;> simp [potential, Rat.sub_self]
      grind

end ProbBMC.GamblersRuin
