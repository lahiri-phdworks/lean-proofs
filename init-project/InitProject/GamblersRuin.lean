import Lean

/-!
# Expected duration of fair gambler's ruin

At each interior balance the next toss adds or removes one coin with equal
probability. Stop at zero or the target. We work with finite trees first,
so no step assumes that the unbounded game ends.
-/

namespace ProbBMC.GamblersRuin

/-- Expected tosses counted up to the cutoff, including the final toss. -/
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
  have bounds (j : Nat) (hj : j ≤ target) :
      0 ≤ potential target j ∧ potential target j ≤ (target : Rat) * target := by
    unfold potential
    have h := Rat.natCast_le_natCast.mpr hj
    have hj₀ : 0 ≤ (j : Rat) := by grind
    have h₁ := Rat.mul_nonneg hj₀ (show 0 ≤ (target : Rat) - j by grind)
    have h₂ := Rat.mul_nonneg hj₀ hj₀
    have h₃ := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ (target : Rat) by grind)
    grind
  induction n generalizing i with
  | zero =>
    have := bounds i hi
    simp only [duration]
    grind
  | succ n ih =>
    simp only [duration]
    split
    · rename_i live
      have left := ih (i - 1) (by omega)
      have right := ih (i + 1) (by omega)
      have step := one_step target i live.1
      have small := bounds i hi
      rw [step, Rat.natCast_add]
      simp only [Rat.natCast_ofNat]
      grind
    · have : potential target i = 0 := by
        have : i = 0 ∨ i = target := by omega
        rcases this with rfl | rfl <;> simp [potential, Rat.sub_self]
      grind

end ProbBMC.GamblersRuin
