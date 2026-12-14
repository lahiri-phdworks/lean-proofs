namespace TwoSquares

theorem square_remainder (x : Nat) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have cases4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases cases4 with h | h | h | h <;> rw [h] <;> decide

/-- Every fourth number starting at 3 is impossible. -/
theorem impossible (x y k : Nat) : x^2 + y^2 ≠ 4*k + 3 := by
  have hx := square_remainder x
  have hy := square_remainder y
  omega

theorem even_of_four (x y n : Nat) (h : x^2 + y^2 = 4*n) : x % 2 = 0 := by
  have hx := square_remainder x
  have hy := square_remainder y
  have zero : x^2 % 4 = 0 := by omega
  have evenSquare : x^2 % 2 = 0 := by omega
  rw [Nat.pow_two, Nat.mul_mod] at evenSquare
  apply Classical.byContradiction
  intro odd
  rw [show x % 2 = 1 by omega] at evenSquare
  contradiction

theorem halve (x : Nat) (h : x % 2 = 0) : x^2 = 4 * (x / 2)^2 := by
  calc
    x^2 = (2 * (x / 2))^2 := congrArg (· ^ 2) (by omega)
    _ = _ := Nat.mul_pow _ _ _

/-- Remove one factor of four at a time until the original obstruction appears. -/
theorem descent (r k x y : Nat) : x^2 + y^2 ≠ 4^r * (4*k + 3) := by
  induction r generalizing x y with
  | zero => simpa using impossible x y k
  | succ r ih =>
    intro h
    rw [show 4^(r+1) = 4 * 4^r from Nat.pow_succ', Nat.mul_assoc] at h
    have hx := even_of_four x y _ h
    have hy := even_of_four y x _ ((Nat.add_comm _ _).trans h)
    rw [halve x hx, halve y hy, ← Nat.mul_add] at h
    exact ih (x / 2) (y / 2) (by omega)

end TwoSquares
