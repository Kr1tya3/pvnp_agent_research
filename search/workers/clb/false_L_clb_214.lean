import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_214

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.or, [5, 21]⟩, ⟨GateOp.or, [0, 22]⟩, ⟨GateOp.and, [19, 23]⟩], output := 24 }

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem counterexample : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 17 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4973 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4973 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) :=
  ⟨c1, f1, by decide +kernel, by decide +kernel, 16, by decide +kernel, by decide +kernel, by decide +kernel⟩

end PEqualNP.Outside.L_clb_214

theorem PEqualNP.Outside.L_clb_214_statement_false : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 17 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4973 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4973 : ℕ).testBit (4 * u.val + v.val))) { C with output := j })) :=
  fun h => h PEqualNP.Outside.L_clb_214.counterexample
