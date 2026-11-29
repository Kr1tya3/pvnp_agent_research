import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_137

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [18, 0]⟩, ⟨GateOp.and, [19, 10]⟩, ⟨GateOp.or, [16, 14]⟩], output := 20 }

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_clb_137

theorem PEqualNP.Outside.L_clb_137 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 14 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (293 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((293 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_137.c1, PEqualNP.Outside.L_clb_137.f1, by decide +kernel, by decide +kernel, 21, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
