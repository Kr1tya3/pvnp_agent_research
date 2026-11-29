import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_178

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [20, 17]⟩], output := 21 }

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_clb_178

theorem PEqualNP.Outside.L_clb_178_counterexample : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4396 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4396 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) :=
  ⟨PEqualNP.Outside.L_clb_178.c1, PEqualNP.Outside.L_clb_178.f1, by decide +kernel, by decide +kernel, 22, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem PEqualNP.Outside.L_clb_178_statement_false : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4396 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4396 : ℕ).testBit (4 * u.val + v.val))) { C with output := j })) :=
  fun h => h PEqualNP.Outside.L_clb_178_counterexample
