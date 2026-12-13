import SumOfCubes
open SumOfCubes

#eval show IO Unit from do
  IO.println "Can we arrange all the unit blocks into a flat square?"
  IO.println "Add one solid cube at a time. Compare the two totals."
  for n in [:7] do
    let s := triangle n
    IO.println s!"side {n} | add {n^3} | total {blocks n} | square {s} x {s} = {s*s}"
  IO.println "From side 3 to 4 the square grows from 6 x 6 to 10 x 10."
  IO.println s!"Two strips and a corner add {2*6*4 + 4^2} dots. The new cube has {4^3} blocks."

example : blocks 4 = 100 := by decide
#print axioms SumOfCubes.cubes_eq_square
