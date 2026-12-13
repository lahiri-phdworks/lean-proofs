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

-- Extended handbook labs. These examples use the definitions above.

def addTo (x y : Nat) : Nat := x + y
def plusThree : Nat → Nat := addTo 3
#eval plusThree 8

theorem chain {A B C : Prop} (f : A → B) (g : B → C) :
    A → C := by
  intro ha
  have hb : B := f ha
  exact g hb

#eval (3 + 4 : Nat) == 7
#check (3 + 4 : Nat) = 7
#eval decide ((3 + 4 : Nat) = 7)

example (n : Nat) : n + 0 = n := rfl
example (n : Nat) : 0 + n = n := Nat.zero_add n

def twiceValue {α : Type} [Add α] (x : α) : α := x + x

#eval twiceValue (7 : Nat)
#eval twiceValue (-3 : Int)
#check @twiceValue
#synth Add Nat

inductive Toss where
  | heads
  | tails
  deriving Repr, DecidableEq

def move (i : Nat) : Toss → Nat
  | .heads => i + 1
  | .tails => i - 1

#eval move 3 .tails

def playOne (target i : Nat) (t : Toss) : Nat :=
  if 0 < i ∧ i < target then move i t else i

example (m : Nat) (t : Toss) : playOne m 0 t = 0 := by
  simp [playOne]

def replay (target i : Nat) : List Toss → Nat
  | [] => i
  | t :: ts => replay target (playOne target i t) ts

#eval replay 3 1 [.heads, .heads, .tails]

theorem replay_zero (m : Nat) (ts : List Toss) :
    replay m 0 ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [replay, playOne, ih]

example (t : Toss) : move 2 t = 3 ∨ move 2 t = 1 := by
  cases t with
  | heads => left; rfl
  | tails => right; rfl

theorem twice_iff (n : Nat) : Twice n ↔ n = 2*(n/2) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    omega
  · intro h
    exact ⟨n/2, h⟩

example (n : Nat) (h : Twice n) : n = 2*(n/2) :=
  (twice_iff n).mp h

example : Twice 18 := by
  apply (twice_iff 18).mpr
  decide

example : ∀ n : Nat, ∃ m : Nat, n < m := by
  intro n
  exact ⟨n+1, Nat.lt_succ_self n⟩

example : ¬ ∃ m : Nat, ∀ n : Nat, n < m := by
  intro h
  obtain ⟨m, biggest⟩ := h
  have bad : m < m := biggest m
  exact Nat.lt_irrefl m bad

theorem grow_stair (t n : Nat) (old : 2*t = n*(n+1)) :
    2*(t+(n+1)) = (n+1)*(n+2) := by
  rw [Nat.mul_add, old]
  grind

theorem staircase_again (n : Nat) :
    2 * triangle n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle]
    exact grow_stair (triangle n) n ih

theorem same_steps (f g step : Nat → Nat)
    (base : f 0 = g 0)
    (hf : ∀ n, f (n+1) = f n + step n)
    (hg : ∀ n, g (n+1) = g n + step n) :
    ∀ n, f n = g n := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih => rw [hf n, hg n, ih]

example (n : Nat) : 6*squares n = n*(n+1)*(2*n+1) := by
  refine same_steps (fun j => 6*squares j)
    (fun j => j*(j+1)*(2*j+1)) (fun j => 6*(j+1)^2)
    (by rfl) ?_ ?_ n
  · intro j
    rw [squares, Nat.mul_add]
  · intro j
    grind

theorem sign_survives (g : Nat → Int)
    (start : g 0 = -1) (flipSign : ∀ n, g (n+1) = -g n) :
    ∀ n, g n ≠ 0 := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    rw [flipSign n]
    omega

theorem apart (x y : Int) (h : x - y ≠ 0) : x ≠ y := by
  intro equal
  rw [equal] at h
  exact h (Int.sub_self y)

theorem parity_clash (w y z : Nat)
    (even : w = 2*y) (odd : w = 2*z + 1) : False := by
  omega

theorem mirror (Z : Int → Prop)
    (reflect : ∀ x, Z x → Z (2-x))
    (right : ∀ x, 1 < x → ¬ Z x)
    (x : Int) (hx : Z x) : x = 1 := by
  by_cases h : 1 < x
  · exact False.elim (right x h hx)
  by_cases left : x < 1
  · have beyond : 1 < 2-x := by omega
    exact False.elim (right (2-x) beyond (reflect x hx))
  omega

end Practice
