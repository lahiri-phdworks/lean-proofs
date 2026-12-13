import FibonacciIdentity
open FibonacciIdentity

#eval show IO Unit from do
  IO.println "Take three consecutive Fibonacci numbers a, b, c."
  IO.println "Subtract the square of the middle from the product of the ends."
  for n in [:10] do
    let a := fib n
    let b := fib (n+1)
    let c := fib (n+2)
    IO.println s!"n={n} | {a}, {b}, {c} | {a*c} - {b*b} = {gap n}"
  IO.println "The next gap is the negative of this one. Starting at -1 gives alternating signs."

example : gap 5 = 1 := by decide
#print axioms FibonacciIdentity.cassini
#print axioms FibonacciIdentity.never_equal
