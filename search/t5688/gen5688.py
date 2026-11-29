#!/usr/bin/env python3
"""gen5688.py ID CHOICE GATES_JSON out.lean : refute the Petersen sampled hypothesis with a found monotone circuit.
CHOICE: list of the OR-input vertex indices (0, 1 or 2 of them); inputs 0..9 vertices, 10 = OR of CHOICE; gate j writes 11+j."""
import sys, json
ID, CH, G, out = sys.argv[1], json.loads(sys.argv[2]), json.loads(sys.argv[3]), sys.argv[4]
S = json.load(open(f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{ID}.json'))['gap']['statement'].strip()
NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, sorted(ins)))}]⟩' for o, ins in G)
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {11 + len(G) - 1} }}

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(G))} <;> simp

end {ns}

theorem {ns} : {S} := by
  intro h
  obtain ⟨x6, hm, hne⟩ := h {ns}.c1 [{", ".join(map(str, CH))}] {ns}.f1 (by decide) (by decide)
  revert hne
  revert hm
  revert x6
  decide +kernel
'''
open(out, 'w').write(src); print('wrote', out)
