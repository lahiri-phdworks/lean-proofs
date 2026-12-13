import SumOfSquares.Layers

namespace SumOfSquares

/-- Multiplying by six avoids any question about rounding during induction. -/
theorem six_times (n : Nat) : 6 * squares n = numerator n := by
  induction n with
  | zero => decide
  | succ n ih =>
    -- Expose the new layer, distribute 6 and replace the old tower using ih.
    rw [squares, Nat.mul_add, ih, next_layer]

/-- The sum of the squares from 1 to n, including the empty sum for n = 0. -/
theorem sum_of_squares (n : Nat) :
    squares n = n * (n + 1) * (2*n + 1) / 6 := by
  change squares n = numerator n / 6
  -- The numerator is exactly six times a natural number, so division is exact.
  rw [← six_times, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

end SumOfSquares
