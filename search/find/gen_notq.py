#!/usr/bin/env python3
"""gen_notq.py ID STATEMENT a b GATES_JSON out.lean : proof of
  ∃ C, FanInTwo C ∧ C.size ≤ k ∧ NotBracket.notCount C ≤ q ∧ Represents G C   (graph given as a row list)
GATES_JSON: [[op, [wires]], ...]; inputs 0..a-1 rows, a..a+b-1 columns; gate j writes wire a+b+j; output = last gate."""
import sys, json
ID, S, a, b, G, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), json.loads(sys.argv[5]), sys.argv[6]
n = a + b; NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, ins))}]⟩' for o, ins in G)
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

-- inputs 0..{a - 1} are the rows, {a}..{n - 1} the columns
def c1 : Circuit := {{ gates := [{gl}], output := {n + len(G) - 1} }}

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(G))} <;> simp

end {ns}

theorem {ns} : {S} :=
  ⟨{ns}.c1, {ns}.f1, by decide +kernel, by decide +kernel, by decide +kernel⟩
'''
open(out, 'w').write(src)
