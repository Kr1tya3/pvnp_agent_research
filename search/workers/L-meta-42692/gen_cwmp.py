#!/usr/bin/env python3
"""gen_cwmp.py ID 'json {gates,outs}' : check a circuit for a cover-witness-marked-pairs step and write its Lean proof.
Reads the statement from pequalnp-proofs/.pnp/ID.json; writes search/workers/ID/NAME.lean."""
import sys, json, re
ID, sol = sys.argv[1], json.loads(sys.argv[2])
gap = json.load(open(f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{ID}.json'))['gap']; S = gap['statement']
Gm = int(re.search(r'graph : Nat := (\d+)', S).group(1))
a, b, c = (int(re.search(rf'let {v} : Nat := (\d+)', S).group(1)) for v in 'abc')
k = int(re.search(r'C.size ≤ (\d+)', S).group(1))
G, (o, p, q) = sol['gates'], sol['outs']
assert len(G) <= k and o < 10 + len(G) and p < 10 + len(G) and q < 10 + len(G)
E = [(i, j) for j in range(8) for i in range(j) if Gm >> (j * (j - 1) // 2 + i) & 1]
for r in range(256):
    W = [(r >> i) & 1 for i in range(8)] + [0, 1]
    for op, ins in G:
        assert all(i < len(W) for i in ins) and 1 <= len(ins) <= 2
        W.append(W[ins[0]] & W[ins[-1]] if op == 'and' else W[ins[0]] | W[ins[-1]] if op == 'or' else 1 - W[ins[0]])
    cov = all(W[i] or W[j] for i, j in E)
    assert W[o] == cov
    if cov: assert W[p] == W[a] ^ W[b] and W[q] == W[b] ^ W[c]
NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{op}, [{", ".join(map(str, ins))}]⟩' for op, ins in G)
src = f'''import Mathlib
import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {o} }}

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(G))} <;> simp

end {ns}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem {ns} : {S} :=
  ⟨{ns}.c1, ⟨{p}, by decide⟩, ⟨{q}, by decide⟩, {ns}.f1, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
'''
import os; os.makedirs(f'/home/ubuntu/pnp_hard/search/workers/{ID}', exist_ok=True)
out = f'/home/ubuntu/pnp_hard/search/workers/{ID}/{NAME}.lean'; open(out, 'w').write(src); print('checked, wrote', out)
