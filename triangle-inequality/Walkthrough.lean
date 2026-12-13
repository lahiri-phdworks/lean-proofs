import TriangleInequality
open TriangleInequality

-- Check all three proposed lengths by squaring. This avoids rounding.
def showRoute (a b c d : Int) (first second direct : Nat) : IO Unit := do
  unless (first : Int)^2 = a^2 + b^2 ∧ (second : Int)^2 = c^2 + d^2 ∧
      (direct : Int)^2 = (a+c)^2 + (b+d)^2 do
    throw (IO.userError "A supplied distance does not match the coordinates.")
  IO.println s!"Moves ({a},{b}) then ({c},{d}) give ({a+c},{b+d})."
  IO.println s!"Direct = {direct} | via B = {first} + {second} = {first+second}"
  IO.println s!"Extra distance = {first+second-direct}\n"

#eval show IO Unit from do
  IO.println "1. A right-angle turn"
  showRoute 3 0 0 4 3 4 5
  IO.println "2. Keep going in the same direction"
  showRoute 3 4 6 8 5 10 15
  IO.println "3. Backtrack along the number line"
  showRoute 5 0 (-2) 0 5 2 3
  IO.println "The direct distance never exceeds the sum of the two legs."

example : |(5 : ℝ) + (-2)| ≤ |(5 : ℝ)| + |(-2 : ℝ)| := absolute_triangle 5 (-2)

#print axioms TriangleInequality.direct_route
#print axioms TriangleInequality.absolute_triangle
