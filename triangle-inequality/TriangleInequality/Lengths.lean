module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace TriangleInequality

/-- Length of the displacement (x,y) in the Euclidean plane. -/
noncomputable def len (x y : ℝ) : ℝ := Real.sqrt (x^2 + y^2)

theorem len_sq (x y : ℝ) : len x y ^ 2 = x^2 + y^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))

/-- The difference between two squares is itself a square in the plane. -/
theorem square_gap (a b c d : ℝ) :
    (len a b * len c d)^2 - (a*c + b*d)^2 = (a*d - b*c)^2 := by
  rw [mul_pow, len_sq, len_sq]
  ring

/-- The planar Cauchy–Schwarz bound. The dot product can be negative,
so compare its square with the square of a nonnegative quantity. -/
theorem dot_bound (a b c d : ℝ) : a*c + b*d ≤ len a b * len c d := by
  have nonneg : 0 ≤ len a b * len c d :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have sq : (a*c + b*d)^2 ≤ (len a b * len c d)^2 :=
    sub_nonneg.mp ((square_gap a b c d).symm ▸ sq_nonneg (a*d - b*c))
  nlinarith

end TriangleInequality
