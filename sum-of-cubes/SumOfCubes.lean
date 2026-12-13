import SumOfCubes.Stacks

namespace SumOfCubes

/-- The sum of the first n cubes equals the square of their side-length sum. -/
theorem cubes_eq_square (n : Nat) : blocks n = triangle n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    -- The old square accounts for all previous cubes. Add just the border.
    rw [blocks, ih, border]

end SumOfCubes
