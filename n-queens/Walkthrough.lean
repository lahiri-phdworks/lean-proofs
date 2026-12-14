import NQueens
open NQueens
#eval solve 4
#eval (List.range 9).map fun n => (solve n).length
#guard (solve 8).length == 92
example : Valid 4 [1,3,0,2] := ((solutions 4 _).mp (by decide)).2
example : (solve 4).length = 2 := by decide
#print axioms NQueens.solutions
#print axioms NQueens.no_three
#print axioms NQueens.unique_boards
