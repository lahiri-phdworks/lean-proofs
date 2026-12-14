import TwoSquares
#eval (List.range 12).map fun n => n^2 % 4
#eval (List.range 8).map fun k => 4*k + 3
example (x y : Nat) : x^2 + y^2 ≠ 2027 := TwoSquares.impossible x y 506
#print axioms TwoSquares.impossible
