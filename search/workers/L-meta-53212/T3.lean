import Mathlib
example (m : Nat) (i j : Fin m) (h : Fin.natAdd m i = Fin.natAdd m j) : i = j := by exact?
