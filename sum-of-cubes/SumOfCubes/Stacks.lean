import Lean

namespace SumOfCubes

/-- Number of dots in rows of lengths 1 through n. -/
def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

/-- Total number of unit cubes in solid cubes of sides 1 through n. -/
def blocks : Nat → Nat
  | 0 => 0
  | n + 1 => blocks n + (n + 1)^3

/-- Two copies of the staircase make an n by (n+1) rectangle. -/
theorem double_triangle (n : Nat) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [triangle, Nat.mul_add, ih]
    grind

/-- Enlarging the square by one new row length adds a cube's worth of dots. -/
theorem border (n : Nat) :
    triangle (n + 1)^2 = triangle n^2 + (n + 1)^3 := by
  -- Multiply the rectangle identity by the width of the new border.
  have strips := congrArg (fun x => x * (n + 1)) (double_triangle n)
  rw [triangle]
  grind

end SumOfCubes
