import HouseRobber
open HouseRobber
#eval rob [2,7,9,3,1]
#eval rob [4,5,4]
#eval [[1],[3,1],[9,3,1],[7,9,3,1],[2,7,9,3,1]].map scores
example : rob [] = 0 := by decide
example : rob [4,5,4] = 8 := by decide
example (w : Nat) (h : Feasible false [2,7,9,3,1] w) : w ≤ 12 :=
  (optimal _).2 w h
#print axioms HouseRobber.optimal
