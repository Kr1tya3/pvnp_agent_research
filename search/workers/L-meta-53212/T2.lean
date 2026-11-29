import Mathlib
def kode : Bool → Bool → Fin 3
  | true, false => 1
  | false, true => 2
  | _, _ => 0
example (m : Nat) (x : Fin m) : ∀ (p q : Bool), (kode p q = if false = true then 2 else 1) → p = true ∧ q = false := by
  decide
example : ∀ (p q : Bool), (kode p q = if false = true then 2 else 1) → p = true ∧ q = false := by
  decide
