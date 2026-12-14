namespace NQueens

-- One entry per row, with columns numbered from zero.
def safe (c : Nat) (rest : List Nat) : Prop :=
  ∀ q ∈ rest.zipIdx 1, c ≠ q.1 ∧ c + q.2 ≠ q.1 ∧ q.1 + q.2 ≠ c

instance (c : Nat) (rest : List Nat) : Decidable (safe c rest) := by
  unfold safe
  infer_instance

inductive Valid (n : Nat) : List Nat → Prop where
  | empty : Valid n []
  | row {c rest} : c < n → safe c rest → Valid n rest → Valid n (c :: rest)

def extend (n : Nat) (rest : List Nat) : List (List Nat) :=
  ((List.range n).filter fun c => decide (safe c rest)).map fun c => c :: rest

def search (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (search n k).flatMap (extend n)

def solve (n : Nat) := search n n

theorem correct (n k : Nat) (b : List Nat) :
    b ∈ search n k ↔ b.length = k ∧ Valid n b := by
  induction k generalizing b with
  | zero =>
    cases b with
    | nil => exact iff_of_true (by simp [search]) ⟨rfl, .empty⟩
    | cons => simp [search]
  | succ k ih =>
    rw [search]
    constructor
    · intro h
      obtain ⟨rest, prior, added⟩ := List.mem_flatMap.mp h
      obtain ⟨c, ok, rfl⟩ := List.mem_map.mp added
      obtain ⟨bound, clear⟩ := List.mem_filter.mp ok
      obtain ⟨len, valid⟩ := (ih rest).mp prior
      exact ⟨by simp [len], .row (List.mem_range.mp bound) (of_decide_eq_true clear) valid⟩
    · rintro ⟨len, valid⟩
      cases valid with
      | empty => simp at len
      | @row c rest bound clear prior =>
        apply List.mem_flatMap.mpr
        refine ⟨rest, (ih rest).mpr ⟨by simpa using len, prior⟩, ?_⟩
        exact List.mem_map.mpr ⟨c, List.mem_filter.mpr
          ⟨List.mem_range.mpr bound, decide_eq_true clear⟩, rfl⟩

theorem solutions (n : Nat) (b : List Nat) :
    b ∈ solve n ↔ b.length = n ∧ Valid n b := correct n n b

theorem no_three (b : List Nat) (len : b.length = 3) : ¬ Valid 3 b := by
  intro valid
  have h := (solutions 3 b).mpr ⟨len, valid⟩
  rw [show solve 3 = [] by decide] at h
  contradiction

end NQueens
