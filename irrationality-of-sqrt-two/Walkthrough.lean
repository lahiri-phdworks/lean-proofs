import SqrtTwo

#eval show IO Unit from do
  IO.println "Could a fraction a/b square to 2? Exact equality needs a*a = 2*b*b."
  for (a,b) in [(1,1), (3,2), (7,5), (17,12), (41,29), (99,70)] do
    let left := a*a
    let right := 2*b*b
    IO.println s!"{a}/{b} | {left} - {right} = {(left : Int) - (right : Int)}"
  IO.println "Even a difference of one rules out that fraction. What rules out every fraction?"
  IO.println "The proof forces both numbers to be even, so any solution could be halved."
  IO.println "For example, a denominator of 40 would force these smaller denominators:"
  for b in [40,20,10,5] do
    IO.println s!"denominator {b} | remainder on division by 2 = {b % 2}"
  IO.println "Five is odd. Every positive starting denominator eventually runs out of factors of 2."

example : 99*99 ≠ 2*(70*70) := SqrtTwo.no_fraction 99 70 (by decide)
#print axioms SqrtTwo.no_fraction
