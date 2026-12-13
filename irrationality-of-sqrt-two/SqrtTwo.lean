import SqrtTwo.Parity

namespace SqrtTwo

/-- No fraction a/b with natural numerator and positive denominator squares to 2. -/
theorem no_fraction (a b : Nat) (hb : 0 < b) : a*a ≠ 2*(b*b) := by
  -- Strong induction allows any smaller denominator and a new numerator.
  induction b using Nat.strongRecOn generalizing a with
  | ind b smaller =>
    intro solution
    obtain ⟨c, d, hd, lt, next⟩ := halve a b hb solution
    exact smaller d lt c hd next

end SqrtTwo
