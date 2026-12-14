namespace TowersOfHanoi

inductive Peg where
  | A | B | C
  deriving DecidableEq, Repr
open Peg

def spare : Peg → Peg → Peg
  | A, B | B, A => C
  | A, C | C, A => B
  | B, C | C, B => A
  | p, _ => p

abbrev Move := Peg × Peg
abbrev tower (n : Nat) (p : Peg) := List.replicate n p

-- A state lists the peg of each disk, largest first. Sizes fix the stack order.
inductive Legal : List Peg → Move → List Peg → Prop where
  | largest {p q : Peg} (n : Nat) (diff : p ≠ q) :
      Legal (p :: tower n (spare p q)) (p,q) (q :: tower n (spare p q))
  | smaller {xs ys m} (p : Peg) : Legal xs m ys → Legal (p :: xs) m (p :: ys)

inductive Plays : List Peg → List Move → List Peg → Prop where
  | done (xs) : Plays xs [] xs
  | next {xs ys zs m ms} : Legal xs m ys → Plays ys ms zs → Plays xs (m :: ms) zs

theorem join {xs ys zs u v} (a : Plays xs u ys) (b : Plays ys v zs) :
    Plays xs (u ++ v) zs := by
  induction a with
  | done => exact b
  | next h _ ih => exact .next h (ih b)

theorem lift {xs ys u} (p : Peg) (a : Plays xs u ys) :
    Plays (p :: xs) u (p :: ys) := by
  induction a with
  | done => exact .done _
  | next h _ ih => exact .next (.smaller p h) ih

def solve : Nat → Peg → Peg → List Move
  | 0, _, _ => []
  | n+1, p, q => solve n p (spare p q) ++ (p,q) :: solve n (spare p q) q

theorem correct (n : Nat) (p q : Peg) (diff : p ≠ q) :
    Plays (tower n p) (solve n p q) (tower n q) := by
  induction n generalizing p q with
  | zero => exact .done []
  | succ n ih =>
    have left : p ≠ spare p q := by cases p <;> cases q <;> first | contradiction | decide
    have right : spare p q ≠ q := by cases p <;> cases q <;> first | contradiction | decide
    unfold tower
    rw [solve, List.replicate_succ, List.replicate_succ]
    exact join (lift p (ih _ _ left)) (.next (.largest n diff) (lift q (ih _ _ right)))

theorem count (n : Nat) (p q : Peg) : (solve n p q).length + 1 = 2^n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have a := ih p (spare p q)
    have b := ih (spare p q) q
    rw [solve, List.length_append, List.length_cons, Nat.pow_succ]
    omega

-- Potential relative to the destination. Off target, first clear the smaller disks.
def cost : List Peg → Peg → Nat
  | [], _ => 0
  | p :: xs, t =>
    if p = t then cost xs t else 2^xs.length + cost xs (spare p t)

theorem home (n : Nat) (t : Peg) : cost (tower n t) t = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, List.replicate_succ, cost, ih]

theorem away (n : Nat) (p q : Peg) (h : p ≠ q) : cost (tower n p) q + 1 = 2^n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have diff : p ≠ spare p q := by cases p <;> cases q <;> first | contradiction | decide
    have prev := ih _ diff
    unfold tower at prev ⊢
    rw [List.replicate_succ, cost, ite_eq_right h, List.length_replicate, Nat.pow_succ]
    omega

theorem size {xs ys m} (h : Legal xs m ys) : xs.length = ys.length := by
  induction h with
  | largest => rfl
  | smaller _ _ ih => simp [ih]

theorem drop_one {xs ys m} (h : Legal xs m ys) (t : Peg) :
    cost xs t ≤ cost ys t + 1 := by
  induction h generalizing t with
  | smaller p edge ih =>
    rw [cost, cost, size edge]
    split
    · exact ih t
    · have := ih (spare p t)
      omega
  | @largest p q n diff =>
    have dp : spare p q ≠ p := by cases p <;> cases q <;> first | contradiction | decide
    have dq : spare p q ≠ q := by cases p <;> cases q <;> first | contradiction | decide
    have rev : spare q p = spare p q := by cases p <;> cases q <;> rfl
    have len : (tower n (spare p q)).length = n := List.length_replicate
    rw [cost, cost, len]
    by_cases a : p = t
    · subst t
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm diff), rev, home]
      have := away n _ _ dp
      omega
    by_cases b : q = t
    · subst t
      rw [ite_eq_right diff, ite_eq_left rfl, home]
      have := away n _ _ dq
      omega
    · have other : spare p q = t := by
        cases p <;> cases q <;> cases t <;> first | contradiction | rfl
      have ap : spare p q ≠ spare p t := by
        rw [other]
        cases p <;> cases t <;> first | contradiction | decide
      have aq : spare p q ≠ spare q t := by
        rw [other]
        cases q <;> cases t <;> first | contradiction | decide
      rw [ite_eq_right a, ite_eq_right b]
      have u := away n _ _ ap
      have v := away n _ _ aq
      omega

theorem bound {xs ys ms} (h : Plays xs ms ys) (t : Peg) :
    cost xs t ≤ cost ys t + ms.length := by
  induction h with
  | done => exact Nat.le_refl _
  | next edge _ ih =>
    have := drop_one edge t
    rw [List.length_cons]
    omega

theorem optimal (n : Nat) (p q : Peg) (diff : p ≠ q) (ms : List Move)
    (h : Plays (tower n p) ms (tower n q)) : (solve n p q).length ≤ ms.length := by
  have lower := bound h q
  rw [home] at lower
  have start := away n p q diff
  have total := count n p q
  omega

end TowersOfHanoi
