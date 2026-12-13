import Lean
import InitProject.GamblersRuin

set_option warningAsError true

namespace ProbBMC

/-- Pick any positive error tolerance ε. From some cutoff N onward,
every term must lie strictly inside the interval (limit - ε, limit + ε). -/
def Converges (seq : Nat → Rat) (limit : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, limit - ε < seq n ∧ seq n < limit + ε

-- Round up, then add one to make the inequality strict.
private theorem nat_above (x : Rat) : ∃ n : Nat, x < (n : Rat) := by
  let n := x.ceil.toNat
  have hc : x.ceil ≤ (n : Int) := by omega
  have h : x ≤ (n : Rat) := by
    exact Rat.le_trans Rat.le_ceil (by simpa only [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr hc))
  exact ⟨n+1, by grind⟩

/-- The expected duration of the fair game, defined as the limit of
the cutoff expectations, is exactly i times the distance to the target. -/
theorem GamblersRuin.expected_duration (target i : Nat) (hi : i ≤ target) :
    Converges (fun n => GamblersRuin.duration target n i)
      ((i : Rat) * (target - (i : Rat))) := by
  intro ε hε
  let c := (target : Rat) * target
  let v := GamblersRuin.potential target i
  -- Choose the cutoff before seeing n. It must work for every later n.
  obtain ⟨N, hN⟩ := nat_above (c * v / ε)
  refine ⟨N, ?_⟩
  intro n hn
  -- These two inequalities give c*v < N*ε ≤ n*ε.
  have upper := (Rat.div_lt_iff hε).mp hN
  have large := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hn)
    (Rat.le_of_lt hε)
  obtain ⟨_, gap, bound⟩ := GamblersRuin.cutoff_bound target n i hi
  have hc : 0 ≤ c := Rat.mul_nonneg (by grind) (by grind)
  -- Subtract c times the nonnegative gap from the cutoff bound.
  have extra := Rat.mul_nonneg hc gap
  change v - ε < _ ∧ _ < v + ε
  -- A small gap gives the desired interval. A gap ≥ ε would force
  -- n*ε ≤ n*gap ≤ c*v, contradicting the strict inequality above.
  by_cases close : v - GamblersRuin.duration target n i < ε
  · grind
  have contra := Rat.mul_le_mul_of_nonneg_left (show ε ≤ v - GamblersRuin.duration target n i by grind)
    (show 0 ≤ (n : Rat) by grind)
  grind

end ProbBMC
