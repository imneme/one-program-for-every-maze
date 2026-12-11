/-
Prints the axioms each headline theorem depends on. Run with
  lake env lean Axioms.lean
A theorem that used `sorry` would list `sorryAx`. The three standard axioms of
Lean's classical mathematics are `propext`, `Classical.choice` and
`Quot.sound`; nothing else should appear below.
-/
import OneProgram

open Picobot

#print axioms any_number
#print axioms any_number_greedy
#print axioms universal
#print axioms any_number_from
#print axioms fns_theorem_5
#print axioms Two.two_mazes
#print axioms Two.two_mazes_from
#print axioms Two.middle_fails
#print axioms Two.add_a_maze
