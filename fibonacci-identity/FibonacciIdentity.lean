import FibonacciIdentity.Neighbors

namespace FibonacciIdentity

/-- Cassini's identity with the left neighbor indexed by n. -/
theorem cassini (n : Nat) : gap n = (-1 : Int)^(n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [flip, ih, Int.pow_succ (-1) (n + 1)]
    grind

/-- The two products never coincide, however large the numbers get. -/
theorem never_equal (n : Nat) : fib n * fib (n + 2) ≠ fib (n + 1)^2 := by
  have unit : gap n = 1 ∨ gap n = -1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [flip]; omega
  unfold gap at unit
  omega

end FibonacciIdentity
