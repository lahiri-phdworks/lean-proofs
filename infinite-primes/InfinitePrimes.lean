module

public import Mathlib.Data.Nat.Prime.Factorial

public section
namespace InfinitePrimes

/-- A prime factor of n! + 1 escapes every candidate up to n. -/
theorem beyond (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p := by
  let p := (n.factorial + 1).minFac
  have positive := Nat.factorial_pos n
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have divides : p ∣ n.factorial + 1 := Nat.minFac_dvd _
  refine ⟨p, prime, ?_⟩
  by_contra small
  have old : p ∣ n.factorial := Nat.dvd_factorial prime.pos (by omega)
  have impossible : p ∣ 1 := (Nat.dvd_add_iff_right old).mpr divides
  exact prime.not_dvd_one impossible

/-- Starting two steps past a factorial, we can avoid primes for any length. -/
theorem gap (length : ℕ) :
    ∃ start : ℕ, 1 < start ∧ ∀ i < length, ¬ Nat.Prime (start + i) := by
  let f := (length + 1).factorial
  have pos : 0 < f := Nat.factorial_pos _
  refine ⟨f + 2, by omega, ?_⟩
  intro i hi prime
  have factor : i + 2 ∣ f := Nat.dvd_factorial (by omega) (by omega)
  have divides : i + 2 ∣ f + 2 + i := by
    rw [show f + 2 + i = f + (i + 2) by omega]
    exact Nat.dvd_add factor (Nat.dvd_refl _)
  rcases (Nat.dvd_prime prime).mp divides with one | whole <;> omega

end InfinitePrimes
