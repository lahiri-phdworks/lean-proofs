import MissingCorners
open MissingCorners
#eval board.length
#eval (board.filter black).length
#eval (board.filter (fun c => !black c)).length
#print axioms MissingCorners.impossible
#eval (remaining 0 10).take 4
#print axioms MissingCorners.covers
#print axioms MissingCorners.classification
