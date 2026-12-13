module

public import TriangleInequality.Lengths

@[expose] public section

namespace TriangleInequality

/-- Two successive displacements cannot give a longer direct distance. -/
theorem triangle (a b c d : ℝ) :
    len (a+c) (b+d) ≤ len a b + len c d := by
  have sq : len (a+c) (b+d) ^ 2 ≤ (len a b + len c d)^2 := by
    rw [len_sq, add_sq (len a b), len_sq, len_sq]
    -- The only terms that differ are twice the dot product and twice
    -- the product of the lengths.
    linarith [dot_bound a b c d]
  have nonneg : 0 ≤ len a b + len c d :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Distance between points given by their Cartesian coordinates. -/
noncomputable def distance (P Q : ℝ × ℝ) : ℝ := len (Q.1 - P.1) (Q.2 - P.2)

/-- Going directly from A to C is at most as long as going via B. -/
theorem direct_route (A B C : ℝ × ℝ) :
    distance A C ≤ distance A B + distance B C := by
  unfold distance
  have route := triangle (B.1 - A.1) (B.2 - A.2) (C.1 - B.1) (C.2 - B.2)
  -- The intermediate coordinates cancel.
  rw [show B.1 - A.1 + (C.1 - B.1) = C.1 - A.1 by ring,
      show B.2 - A.2 + (C.2 - B.2) = C.2 - A.2 by ring] at route
  exact route

/-- The number-line version follows by setting both vertical movements to zero. -/
theorem absolute_triangle (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  simpa [len, Real.sqrt_sq_eq_abs] using triangle x 0 y 0

end TriangleInequality
