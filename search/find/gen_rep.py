#!/usr/bin/env python3
"""gen_rep.py ID STATEMENT a b MASK KIND 'json gates' out.lean : the circuit, its FanInTwo/Monotone2 proof, decide."""
import sys, json
ID, S, a, b, M, KIND, G, out = sys.argv[1], sys.argv[2].strip(), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6], json.loads(sys.argv[7]), sys.argv[8]
n = a if KIND in ('TWOLIT', 'TWOLITM') else a + b
def run(W):
    for o, ins in G: W.append(W[ins[0]] & W[ins[1]] if o == 'and' else W[ins[0]] | W[ins[1]] if o == 'or' else 1 - W[ins[0]])
    return W[-1]
if KIND in ('TWOLIT', 'TWOLITM'):
    n = a
    for i in range(n):
        for j in range(i, n):
            assert run([int(x in (i, j)) for x in range(n)]) == (M >> (n * i + j)) & 1
else:
    for u in range(a):
        for v in range(b):
            assert run([int(i == u) for i in range(a)] + [int(j == v) for j in range(b)]) == (M >> (b * u + v)) & 1
if KIND in ('MON', 'TWOLITM', 'MONRB'): assert all(o in ('and', 'or') for o, _ in G)
NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, ins))}]⟩' for o, ins in G)
P = 'PEqualNP.MetaComplexity.Monotone2' if KIND in ('MON', 'TWOLITM', 'MONRB') else 'PEqualNP.MetaComplexity.FanInTwo'
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {n + len(G) - 1} }}

theorem f1 : {P} c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(G))} <;> simp

end {ns}

theorem {ns} : {S} :=
  ⟨{ns}.c1, {ns}.f1, {'by decide +kernel, ' if KIND in ('MONRB', 'FULLRB') else ''}by decide +kernel, by decide +kernel⟩
'''
open(out, 'w').write(src)
