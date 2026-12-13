import Lean

namespace FibonacciIdentity

/-- Index from zero. Integer arithmetic lets the difference be negative. -/
def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Compare the product of the two neighbors with the middle square. -/
def gap (n : Nat) : Int := fib n * fib (n + 2) - fib (n + 1)^2

/-- Moving the three-number window forward reverses the sign. -/
theorem flip (n : Nat) : gap (n + 1) = -gap n := by
  unfold gap
  -- If the first two entries are a,b, the next two are a+b,a+2b.
  simp only [fib]
  grind

end FibonacciIdentity
