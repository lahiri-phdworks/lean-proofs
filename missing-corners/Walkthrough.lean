import MissingCorners
open MissingCorners
#eval board.length
#eval (board.filter black).length
#eval (board.filter (fun c => !black c)).length
#print axioms MissingCorners.impossible
