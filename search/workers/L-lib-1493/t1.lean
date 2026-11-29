import Mathlib
section
variable {k : ℕ} [dec : ∀ Q : Prop, Decidable Q]
def foo (X S : Finset (Fin k)) : Finset (Fin k) := X ∩ S
set_option pp.explicit true in
#print foo
def bar (X : Finset (Fin k)) : List Bool := List.ofFn (fun j : Fin k => decide (j ∈ X))
set_option pp.explicit true in
#print bar
end
