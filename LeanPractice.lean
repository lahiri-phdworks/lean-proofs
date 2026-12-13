import Lean

/-!
Companion to LeanHandbook.tex. From the repository root run
  lean +leanprover/lean4:v4.36.0 LeanPractice.lean
These small exercises use Lean alone. The full project theorems live in
their respective folders. Try hiding each proof body before reading it.
-/
namespace Practice

-- 1. Sum of cubes: first prove the staircase identity.
def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

#eval triangle 4
#check Nat.mul_add

theorem double_triangle (n : Nat) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [triangle, Nat.mul_add, ih]
    grind

-- 2. Sum of squares: expose the same quantity in two different forms.
def squares : Nat → Nat
  | 0 => 0
  | n + 1 => squares n + (n + 1)^2

theorem layers (n : Nat) : 6 * squares n = n * (n+1) * (2*n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [squares, Nat.mul_add, ih]
    grind

example : squares 4 = 30 := by decide

-- Give each equality its own justification.
example (n : Nat) : 6 * squares (n+1) = n*(n+1)*(2*n+1) + 6*(n+1)^2 := by
  calc
    6 * squares (n+1) = 6 * (squares n + (n+1)^2) := by rw [squares]
    _ = 6 * squares n + 6*(n+1)^2 := Nat.mul_add _ _ _
    _ = n*(n+1)*(2*n+1) + 6*(n+1)^2 := by rw [layers]

-- 3. Fibonacci: the local algebra behind the sign change.
theorem flip (a b : Int) :
    b*(a+2*b) - (a+b)^2 = -(a*(a+b) - b^2) := by
  grind

example (x : Int) (h : x = 1 ∨ x = -1) : x ≠ 0 := by
  rcases h with pos | neg
  · rw [pos]
    decide
  · rw [neg]
    decide

-- 4. Irrationality: a smaller lesson on building and using witnesses.
def Twice (n : Nat) : Prop := ∃ k : Nat, n = 2*k

theorem twice_sum (a b : Nat) (ha : Twice a) (hb : Twice b) :
    Twice (a+b) := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨k, hk⟩ := hb
  refine ⟨j+k, ?_⟩
  rw [hj, hk, Nat.mul_add]

example : Twice (4+6) :=
  twice_sum 4 6 ⟨2, rfl⟩ ⟨3, rfl⟩

-- 5. Triangle inequality: cancellation of one coordinate of a detour.
structure Point where
  x : Int
  y : Int

def dx (p q : Point) : Int := q.x - p.x

theorem cancel (p q r : Point) : dx p q + dx q r = dx p r := by
  unfold dx
  omega

#eval dx ⟨5, 0⟩ ⟨2, 0⟩

-- 6. Gambler's ruin: learn the cutoff argument on a constant sequence.
def Converges (s : Nat → Rat) (v : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, v - ε < s n ∧ s n < v + ε

theorem constant_limit (v : Rat) : Converges (fun _ => v) v := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  constructor
  · grind
  · grind

-- 7. The final RH proof has this logical form.
theorem finish {A B : Prop} (step : A → B) (known : A) : B :=
  step known

example {A B : Prop} (step : A → B) (known : A) : B := by
  apply step
  exact known

#check @finish
#print axioms layers

end Practice
