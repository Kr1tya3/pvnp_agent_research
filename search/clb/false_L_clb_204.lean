import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_204

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [18, 11]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [20, 5]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [23, 24]⟩, ⟨GateOp.or, [22, 25]⟩], output := 17 }

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem counterexample : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4733 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4733 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) :=
  ⟨c1, f1, by decide +kernel, by decide +kernel, 26, by decide +kernel, by decide +kernel, by decide +kernel⟩

end PEqualNP.Outside.L_clb_204

theorem PEqualNP.Outside.L_clb_204_statement_false : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4733 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4733 : ℕ).testBit (4 * u.val + v.val))) { C with output := j })) :=
  fun h => h PEqualNP.Outside.L_clb_204.counterexample
