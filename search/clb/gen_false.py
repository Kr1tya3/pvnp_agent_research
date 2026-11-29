#!/usr/bin/env python3
"""gen_false.py ID 'json [gates, out1, out2]' out.lean : a Lean proof that the Rule-out statement of ID is false,
from a circuit (checked in Python first)."""
import sys, json, re
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/clb')
import sat2
ID, (C, o1, o2), out = sys.argv[1], json.loads(sys.argv[2]), sys.argv[3]
S = json.load(open(f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{ID}.json'))['gap']['statement'].strip()
assert S.startswith('¬ (') and S.endswith(')'); INNER = S[3:-1]
k = int(re.search(r'C\.size ≤ (\d+)', S).group(1)); M = int(re.findall(r'\((\d+) : ℕ\)\.testBit', S)[0])
sat2.verify(M, C, o1, o2); assert len(C) <= k
NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, ins))}]⟩' for o, ins in C)
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {o1} }}

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(C))} <;> simp

theorem counterexample : ({INNER}) :=
  ⟨c1, f1, by decide +kernel, by decide +kernel, {o2}, by decide +kernel, by decide +kernel, by decide +kernel⟩

end {ns}

theorem {ns}_statement_false : ¬ ({S}) :=
  fun h => h {ns}.counterexample
'''
open(out, 'w').write(src); print('wrote', out, M, k, len(C))
