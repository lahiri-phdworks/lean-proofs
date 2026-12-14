namespace MissingCorners

abbrev Cell := Nat × Nat

def board : List Cell :=
  ((List.range 64).filter fun i => i != 0 && i != 63).map
    fun i => (i / 8, i % 8)

def black (c : Cell) : Bool := (c.1 + c.2) % 2 == 0

-- List the left or upper square first.
def adjacent (a b : Cell) : Prop :=
  b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1)

inductive Paired : List Cell → Prop where
  | empty : Paired []
  | tile {a b rest} : adjacent a b → Paired rest → Paired (a :: b :: rest)

theorem opposite {a b : Cell} (h : adjacent a b) : black b = !black a := by
  apply Bool.eq_iff_iff.mpr
  rcases h with rfl | rfl <;> simp [black] <;> omega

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

end MissingCorners
