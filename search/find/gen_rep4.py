#!/usr/bin/env python3
"""gen_rep4.py ID MASK K 'json gates' out.lean : proof of
∃ C, FanInTwo C ∧ C.size ≤ K ∧ Represents (fun u v : Fin 4 => (MASK : ℕ).testBit (4 * u.val + v.val)) C"""
import sys, json
ID, M, K, G, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), json.loads(sys.argv[4]), sys.argv[5]
N = int(sys.argv[6]) if len(sys.argv) > 6 else 4
n = 2 * N
# verify on the 16 one-a-side inputs
for u in range(N):
    for v in range(N):
        W = [int(i == u) for i in range(N)] + [int(j == v) for j in range(N)]
        for o, ins in G: W.append(W[ins[0]] & W[ins[1]] if o == 'and' else W[ins[0]] | W[ins[1]] if o == 'or' else 1 - W[ins[0]])
        assert W[-1] == (M >> (N * u + v)) & 1
NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, ins))}]⟩' for o, ins in G)
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {n + len(G) - 1} }}

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(G))} <;> simp

end {ns}

theorem {ns} : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ {K} ∧ PEqualNP.Represents.Represents (fun u v : Fin {N} => ({M} : ℕ).testBit ({N} * u.val + v.val)) C :=
  ⟨{ns}.c1, {ns}.f1, by decide, by decide⟩
'''
open(out, 'w').write(src)
