import MontyHall
open MontyHall Door
#eval worlds.map fun w => (w.1, w.2, openedBy A w, wins A w)
#eval (worlds.filter (wins A)).length
#eval givenDoor A B
#eval preferB.map fun w => (w.1, openedBy A w, wins A w)
#print axioms MontyHall.legal
#print axioms MontyHall.switch_iff
#print axioms MontyHall.rates
#print axioms MontyHall.conditional
#print axioms MontyHall.biased
