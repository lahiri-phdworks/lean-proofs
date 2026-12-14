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
    have left : p ≠ spare p q := by cases p <;> cases q <;> decide +revert
    have right : spare p q ≠ q := by cases p <;> cases q <;> decide +revert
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
    have diff : p ≠ spare p q := by cases p <;> cases q <;> decide +revert
    have prev := ih _ diff
    rw [List.replicate_succ, cost, if_neg h, List.length_replicate, Nat.pow_succ]
    omega

end TowersOfHanoi
