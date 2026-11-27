#!/usr/bin/env python3
"""gen_repm.py ID MASK K 'json gates' out.lean N : proof of
PEqualNP.Represents.RepSizeAtMost (fun u v : Fin N => (MASK : ℕ).testBit (N * u.val + v.val)) K  (AND/OR only)"""
import sys, json
ID, M, K, G, out, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), json.loads(sys.argv[4]), sys.argv[5], int(sys.argv[6])
n = 2 * N
assert all(o in ('and', 'or') for o, _ in G)
for u in range(N):
    for v in range(N):
        W = [int(i == u) for i in range(N)] + [int(j == v) for j in range(N)]
        for o, ins in G: W.append(W[ins[0]] & W[ins[1]] if o == 'and' else W[ins[0]] | W[ins[1]])
        assert W[-1] == (M >> (N * u + v)) & 1
NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, ins))}]⟩' for o, ins in G)
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {n + len(G) - 1} }}

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(G))} <;> simp

end {ns}

theorem {ns} : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin {N} => ({M} : ℕ).testBit ({N} * u.val + v.val)) {K} :=
  ⟨{ns}.c1, {ns}.f1, by decide, by decide⟩
'''
open(out, 'w').write(src)
