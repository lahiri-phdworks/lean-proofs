namespace MontyHall

inductive Door where
  | A | B | C
  deriving DecidableEq, Repr
open Door

def third : Door → Door → Door
  | A, B | B, A => C
  | A, C | C, A => B
  | _, _ => A

-- If the initial choice is correct the host may use either tie-breaking rule.
def reveal (pick prize : Door) (coin : Bool) : Door :=
  if pick ≠ prize then third pick prize
  else match pick with
    | A => if coin then B else C
    | B => if coin then A else C
    | C => if coin then A else B

theorem legal (pick prize : Door) (coin : Bool) :
    reveal pick prize coin ≠ pick ∧ reveal pick prize coin ≠ prize := by
  cases pick <;> cases prize <;> cases coin <;> decide

-- This argument works even for a host with a biased tie-breaking rule.
theorem switch_iff (pick prize opened : Door)
    (hp : opened ≠ pick) (hg : opened ≠ prize) :
    third pick opened = prize ↔ pick ≠ prize := by
  cases pick <;> cases prize <;> cases opened <;> first | contradiction | decide

abbrev Outcome := Door × Bool

-- Independent uniform prize and fair coin. Keep both coin outcomes even
-- when the host has only one legal door.
def worlds : List Outcome :=
  [A,B,C].flatMap fun d => [(d,true), (d,false)]

def openedBy (pick : Door) (w : Outcome) := reveal pick w.1 w.2

def wins (pick : Door) (w : Outcome) : Bool :=
  third pick (openedBy pick w) == w.1

theorem rates (pick : Door) :
    worlds.length = 6 ∧ (worlds.filter (wins pick)).length = 4 ∧
      (worlds.filter fun w => w.1 == pick).length = 2 := by
  cases pick <;> decide

def givenDoor (pick opened : Door) :=
  worlds.filter fun w => openedBy pick w == opened

theorem conditional (pick opened : Door) (diff : opened ≠ pick) :
    (givenDoor pick opened).length = 3 ∧
      ((givenDoor pick opened).filter (wins pick)).length = 2 := by
  cases pick <;> cases opened <;> first | contradiction | decide

-- With A selected, a deterministic host prefers B whenever possible.
def preferB := worlds.filter fun w => w.2

theorem biased :
    (preferB.filter (wins A)).length = 2 ∧ preferB.length = 3 ∧
    (preferB.filter fun w => openedBy A w == B).length = 2 ∧
    ((preferB.filter fun w => openedBy A w == B).filter (wins A)).length = 1 ∧
    (preferB.filter fun w => openedBy A w == C).length = 1 ∧
    ((preferB.filter fun w => openedBy A w == C).filter (wins A)).length = 1 := by
  decide

end MontyHall
