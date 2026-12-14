import TowersOfHanoi
open TowersOfHanoi Peg
#eval solve 3 A C
#eval (List.range 9).map fun n => (solve n A C).length
example : Plays (tower 3 A) (solve 3 A C) (tower 3 C) := correct 3 A C (by decide)
example (ms : List Move) (h : Plays (tower 3 A) ms (tower 3 C)) : 7 ≤ ms.length :=
  optimal 3 A C (by decide) ms h
#print axioms TowersOfHanoi.correct
#print axioms TowersOfHanoi.count
#print axioms TowersOfHanoi.optimal
