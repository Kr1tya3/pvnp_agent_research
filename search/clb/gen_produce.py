#!/usr/bin/env python3
"""gen_produce.py ID out.lean : find (SAT, sat2.py) a monotone two-output circuit for an L-clb Produce step,
check it in Python against Represents/Monotone2, and write the Lean witness proof (decide)."""
import sys, json, re
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/clb')
import sat2

ID, out = sys.argv[1], sys.argv[2]
SOLVER = sys.argv[3] if len(sys.argv) > 3 else 'cadical195'
S = json.load(open(f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{ID}.json'))['gap']['statement'].strip()
REFUTE = S.startswith('¬')   # Rule-out step: write a Lean proof that its statement is false
if REFUTE:
    assert S.startswith('¬ (') and S.endswith(')')
    INNER = S[3:-1]
k = int(re.search(r'C\.size ≤ (\d+)', S).group(1))
Ms = set(re.findall(r'\((\d+) : ℕ\)\.testBit', S)); assert len(Ms) == 1
M = int(Ms.pop())
if SOLVER == 'union':
    import ext
    res = ext.union(M, k)
elif SOLVER.startswith('ext'):   # ext / ext-neg: fix a minimum circuit of one graph as the first gates, finish the other
    import ext
    res = ext.search(M, k, 400, ('neg', 'pos') if SOLVER == 'ext-neg' else ('pos', 'neg'))
elif SOLVER.startswith('sym:'):   # no dead gates, adjacent independent gates ordered: exactly k gates
    res, dt = sat2.solve(M, k, sym=True, solver=SOLVER[4:])
    print(ID, 'size', k, 'SAT' if res else 'UNSAT', f'{dt:.1f}s', flush=True)
else:
    res, dt = sat2.solve(M, k, sym=False, solver=SOLVER)   # exactly k gates, dead gates allowed (so covers every size <= k)
    print(ID, 'size', k, 'SAT' if res else 'UNSAT', f'{dt:.1f}s', flush=True)
assert res, f'{ID}: no circuit of {k} gates found'
C, o1, o2 = res
sat2.verify(M, C, o1, o2)
n = 8; size = len(C)
assert size <= k and o1 < n + size and o2 < n + size
for g, (o, ins) in enumerate(C):
    assert o in ('and', 'or') and len(ins) == 2 and all(i < n + g for i in ins)
NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, ins))}]⟩' for o, ins in C)
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {o1} }}

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * size)} <;> simp

end {ns}

theorem {ns}{'_counterexample' if REFUTE else ''} : {('(' + INNER + ')') if REFUTE else S} :=
  ⟨{ns}.c1, {ns}.f1, by decide +kernel, by decide +kernel, {o2}, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
'''
assert '"' not in src
open(out, 'w').write(src)
print('wrote', out, 'size', size, 'outputs', o1, o2, json.dumps(C))
