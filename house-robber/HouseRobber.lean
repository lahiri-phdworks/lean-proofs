namespace HouseRobber

-- The flag is true when the previous house was taken.
inductive Feasible : Bool → List Nat → Nat → Prop where
  | empty (blocked) : Feasible blocked [] 0
  | skip {xs amount} (blocked x) : Feasible false xs amount →
      Feasible blocked (x :: xs) amount
  | take {xs amount} (x) : Feasible true xs amount →
      Feasible false (x :: xs) (x + amount)

-- The first entry is the best free total. The second is the best blocked total.
def step (x : Nat) (p : Nat × Nat) := (max p.1 (x + p.2), p.1)

def scores (xs : List Nat) := xs.foldr step (0, 0)

def rob (xs : List Nat) := (scores xs).1

def Best (blocked : Bool) (xs : List Nat) (v : Nat) : Prop :=
  Feasible blocked xs v ∧ ∀ w, Feasible blocked xs w → w ≤ v

theorem both (xs : List Nat) :
    Best false xs (scores xs).1 ∧ Best true xs (scores xs).2 := by
  induction xs with
  | nil =>
    constructor <;> exact ⟨.empty _, by intro w h; cases h; exact Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨⟨free, freeBound⟩, ⟨blocked, blockedBound⟩⟩ := ih
    change Best false _ (max (scores xs).1 (x + (scores xs).2)) ∧
      Best true _ (scores xs).1
    refine ⟨⟨?_, ?_⟩, ⟨.skip true x free, ?_⟩⟩
    · by_cases h : (scores xs).1 ≤ x + (scores xs).2
      · rw [Nat.max_eq_right h]
        exact .take x blocked
      · rw [Nat.max_eq_left (by omega)]
        exact .skip false x free
    · intro w h
      cases h with
      | skip _ _ rest => exact Nat.le_trans (freeBound _ rest) (Nat.le_max_left _ _)
      | take _ rest =>
        exact Nat.le_trans (Nat.add_le_add_left (blockedBound _ rest) x) (Nat.le_max_right _ _)
    · intro w h
      cases h with
      | skip _ _ rest => exact freeBound _ rest

theorem optimal (xs : List Nat) : Best false xs (rob xs) := (both xs).1

end HouseRobber
