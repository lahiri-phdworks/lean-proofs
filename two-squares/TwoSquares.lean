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

end TwoSquares
