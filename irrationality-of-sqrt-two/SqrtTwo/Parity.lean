import Lean

namespace SqrtTwo

/-- If x squared is even, x is twice a natural number. -/
theorem square_even (x y : Nat) (h : x*x = 2*y) : ∃ k, x = 2*k := by
  refine ⟨x / 2, ?_⟩
  -- If the division leaves a remainder, x must be odd.
  by_cases even : x = 2 * (x / 2)
  · exact even
  have odd : x = 2*(x / 2) + 1 := by omega
  let k := x / 2
  have expansion : x*x = 2*(2*k*k + 2*k) + 1 := by
    change x = 2*k + 1 at odd
    rw [odd]
    grind
  omega

/-- A solution with positive denominator b gives one with denominator b/2. -/
theorem halve (a b : Nat) (hb : 0 < b) (h : a*a = 2*(b*b)) :
    ∃ c d : Nat, 0 < d ∧ d < b ∧ c*c = 2*(d*d) := by
  obtain ⟨c, rfl⟩ := square_even a (b*b) h
  have h' : b*b = 2*(c*c) := by grind
  obtain ⟨d, rfl⟩ := square_even b (c*c) h'
  exact ⟨c, d, by omega, by omega, by grind⟩

end SqrtTwo
