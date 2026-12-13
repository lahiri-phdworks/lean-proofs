import SumOfSquares
open SumOfSquares

#eval show IO Unit from do
  IO.println "Stack square layers. Each new layer of side n adds n times n blocks."
  for n in [:7] do
    IO.println s!"n={n} | add {n^2} | total {squares n} | formula {numerator n}/6 = {numerator n / 6}"
  IO.println "Why multiply by 6? It lets us compare whole numbers before dividing."
  IO.println s!"From 3 to 4, the numerator grows by {numerator 4 - numerator 3} = 6 times {4^2}."
  IO.println s!"For 100 layers, the count is {squares 100}."

example : squares 100 = 338350 := by
  rw [sum_of_squares]

#print axioms SumOfSquares.sum_of_squares
