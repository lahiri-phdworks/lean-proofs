namespace MissingCorners

abbrev Cell := Nat × Nat

def board : List Cell :=
  ((List.range 64).filter fun i => i != 0 && i != 63).map
    fun i => (i / 8, i % 8)

def black (c : Cell) : Bool := (c.1 + c.2) % 2 == 0

-- Allow either direction around the board.
def adjacent (a b : Cell) : Prop :=
  b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1) ∨
  a = (b.1 + 1, b.2) ∨ a = (b.1, b.2 + 1)

inductive Paired : List Cell → Prop where
  | empty : Paired []
  | tile {a b rest} : adjacent a b → Paired rest → Paired (a :: b :: rest)

theorem opposite {a b : Cell} (h : adjacent a b) : black b = !black a := by
  apply Bool.eq_iff_iff.mpr
  rcases h with rfl | rfl | rfl | rfl <;> simp [black] <;> omega

theorem balanced {cells : List Cell} (h : Paired cells) :
    2 * (cells.filter black).length = cells.length := by
  induction h with
  | empty => rfl
  | @tile a b rest edge _ ih =>
    cases ha : black a <;> simp [List.filter, opposite edge, ha] <;> omega

/-- No reordering of the remaining squares splits into adjacent pairs. -/
theorem impossible (cells : List Cell) (perm : cells.Perm board) :
    ¬ Paired cells := by
  intro tiling
  have count := balanced tiling
  rw [(perm.filter black).length_eq, perm.length_eq] at count
  have unequal : 2 * (board.filter black).length ≠ board.length := by decide
  exact unequal count

-- Visit columns 1 through 7 in a snake, then return along column 0.
def visit (i : Nat) : Cell :=
  if i < 56 then
    (i / 7, if i / 7 % 2 == 0 then i % 7 + 1 else 7 - i % 7)
  else (63 - i, 0)

def atStep (i : Nat) := visit (i % 64)

theorem step (i : Nat) : adjacent (atStep i) (atStep (i+1)) := by
  have check : ∀ j : Fin 64, adjacent (visit j.val) (atStep (j.val+1)) := by
    unfold adjacent
    decide
  have h := check ⟨i % 64, by omega⟩
  change adjacent (atStep i) (visit ((i % 64 + 1) % 64)) at h
  rw [show (i % 64 + 1) % 64 = (i + 1) % 64 by omega] at h
  exact h

def run (i : Nat) : Nat → List Cell
  | 0 => []
  | n+1 => atStep i :: run (i+1) n

theorem pairs (n i : Nat) : Paired (run i (2*n)) := by
  induction n generalizing i with
  | zero => exact .empty
  | succ n ih =>
    rw [Nat.mul_succ, run, run]
    exact .tile (step i) (ih (i+2))

theorem join {xs ys : List Cell} (hx : Paired xs) (hy : Paired ys) :
    Paired (xs ++ ys) := by
  induction hx with
  | empty => exact hy
  | tile h _ ih => exact .tile h ih

-- The holes occur at steps i and i+d+1. The two runs skip precisely those steps.
def remaining (i d : Nat) := run (i+1) d ++ run (i+d+2) (62-d)

theorem construct (i d : Nat) (_bound : d ≤ 62) (even : d % 2 = 0) :
    Paired (remaining i d) := by
  apply join
  · have h := pairs (d/2) (i+1)
    rwa [show 2*(d/2) = d by omega] at h
  · have h := pairs ((62-d)/2) (i+d+2)
    rwa [show 2*((62-d)/2) = 62-d by omega] at h

theorem splitRun (a b i : Nat) : run i (a+b) = run i a ++ run (i+a) b := by
  induction a generalizing i with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add, run, run, ih, List.cons_append,
        show i+1+a = i+a.succ by omega]

theorem lap (i : Nat) : (run i 64).Perm (run 0 64) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    apply List.Perm.trans _ ih
    rw [show 64 = 63 + 1 by rfl, splitRun 63 1, show run (i+1+63) 1 = [atStep (i+1+63)] by rfl]
    have back : atStep (i+1+63) = atStep i := by
      unfold atStep
      rw [show (i+1+63)%64 = i%64 by omega]
    rw [back]
    exact List.perm_append_comm

theorem restore (i d : Nat) (bound : d ≤ 62) :
    (atStep i :: atStep (i+d+1) :: remaining i d).Perm (run 0 64) := by
  apply List.Perm.trans _ (lap i)
  have he : run i 64 = atStep i :: run (i+1) (d + (62-d+1)) := by
    rw [show d+(62-d+1) = 63 by omega]; rfl
  rw [he, splitRun, run, show i+1+d = i+d+1 by omega]
  apply List.Perm.cons
  exact List.perm_middle.symm

theorem classification (i d : Nat) (bound : d ≤ 62) :
    (∃ cells, cells.Perm (remaining i d) ∧ Paired cells) ↔
      black (atStep i) ≠ black (atStep (i+d+1)) := by
  constructor
  · rintro ⟨cells, perm, tiles⟩
    have h := (perm.cons (atStep (i+d+1))).cons (atStep i)
    have full := h.trans (restore i d bound)
    have size := full.length_eq
    have count := (full.filter black).length_eq
    have bal := balanced tiles
    rw [show (run 0 64).length = 64 by decide] at size
    rw [show ((run 0 64).filter black).length = 32 by decide] at count
    intro same
    cases c : black (atStep (i+d+1)) <;>
      simp [List.filter, same, c] at count size <;> omega
  · intro different
    have parity : ∀ j : Fin 64, black (visit j.val) = (j.val % 2 == 1) := by decide
    have color (n : Nat) : black (atStep n) = (n % 2 == 1) := by
      change black (visit (n % 64)) = _
      exact (parity ⟨n%64, by omega⟩).trans (by simp [Nat.mod_mod_of_dvd])
    rw [color, color] at different
    refine ⟨_, .refl _, construct i d bound ?_⟩
    by_cases h : d % 2 = 0
    · exact h
    · exact False.elim (different (by rw [show (i+d+1)%2 = i%2 by omega]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem covers : (run 0 64).Perm ((List.range 64).map fun i => (i / 8, i % 8)) := by
  decide

end MissingCorners
