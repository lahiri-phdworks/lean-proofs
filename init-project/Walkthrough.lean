import InitProject

open ProbBMC.GamblersRuin

/- Run with lake env lean Walkthrough.lean after lake build.
These are exact averages over both branches of each toss. -/
#eval show IO Unit from do
  IO.println "1. Start with 1 coin. Stop at 0 or 3. How many fair tosses will you use?"
  IO.println "   Tails takes you to 0. Heads takes you to 2. Count the toss either way."
  IO.println "   A cutoff limits how many tosses we count, even if the game continues."
  let loss := duration 3 1 0
  let win := duration 3 1 2
  IO.println s!"   With two tosses available, the first leaves either {loss} or {win} more."
  IO.println s!"   Average = 1 + ({loss} + {win}) / 2 = {duration 3 2 1} tosses."
  IO.println "\n2. Let the cutoff grow. The proposed mean is 1 * (3 - 1) = 2."
  for n in [:7] do
    let d := duration 3 n 1
    IO.println s!"   cutoff {n} | mean counted = {d} | gap to 2 = {potential 3 1 - d}"
  IO.println "\n3. Why try the product of the two distances?"
  IO.println "   At either end the product is zero. In the middle it pays for one toss."
  for i in [:5] do
    IO.println s!"   target 4 | balance {i} | product = {potential 4 i}"
  IO.println s!"   At 2 coins, 1 + ({potential 4 1} + {potential 4 3}) / 2 = {potential 4 2}."
  IO.println "\n4. Test the error bound at cutoff 4, starting at 1 with target 3."
  let gap := potential 3 1 - duration 3 4 1
  IO.println s!"   (9 + 4) * gap = {13 * gap}, at most 9 * 2 = {9 * potential 3 1}."
  IO.println "   The proof bounds the gap by 18 / (9 + n) for every cutoff n."
  IO.println "   This shrinks to zero, so the mean approaches 2."
  IO.println "\n5. Apply the proved formula to a longer game."
  IO.println s!"   Start at 3, stop at 0 or 10. Expected tosses = {potential 10 3}."
  IO.println "   This is an average. Three tails in a row would end this game in 3 tosses."

example : ProbBMC.Converges (fun n => duration 10 n 3) 21 := by
  have game := expected_duration 10 3 (by decide)
  have value : ((3 : Nat) : Rat) * (((10 : Nat) : Rat) - ((3 : Nat) : Rat)) = 21 := by decide
  rw [value] at game
  exact game

#print axioms ProbBMC.GamblersRuin.expected_duration
