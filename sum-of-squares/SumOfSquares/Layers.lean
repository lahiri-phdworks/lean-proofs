import Lean

namespace SumOfSquares

/-- A tower with square layers of side lengths 1 through n. -/
def squares : Nat → Nat
  | 0 => 0
  | n + 1 => squares n + (n + 1)^2

/-- Keep the factor of six until the end so all arithmetic stays exact. -/
def numerator (n : Nat) : Nat := n * (n + 1) * (2*n + 1)

/-- The proposed formula grows by six copies of the new layer. -/
theorem next_layer (n : Nat) :
    numerator (n + 1) = numerator n + 6 * (n + 1)^2 := by
  unfold numerator
  grind

end SumOfSquares
