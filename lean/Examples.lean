import Recognize
open ByPaths
-- Bit (3*i+j) signals that the turn from i to j is allowed.
def indexed (n : Nat) (i j : Fin 3) := n.testBit (3*i.val+j.val)
def tests : List Nat := (List.range 512).filter (fun n =>
  recognize ([0,1,2] : List (Fin 3)) (indexed n))
#eval tests

example : ¬ Universal (fun a b : Fin 3 => indexed 509 a b = true) := by
  rw [← recognize_iff [0,1,2] (by intro i; simp; omega)]
  decide

example : Universal (fun a b : Fin 3 => indexed 511 a b = true) := by
  rw [← recognize_iff [0,1,2] (by intro i; simp; omega)]
  decide
