#!/usr/bin/env python3
"""gen.py NAME STATEMENT SOLUTION_JSON out.lean : proof of an ordered-outputs witness step from solve.py's answer."""
import sys, json
NAME, S, sol, out = sys.argv[1], sys.argv[2].strip(), json.loads(sys.argv[3]), sys.argv[4]
K = int(sys.argv[5]) if len(sys.argv) > 5 else 4   # thermometer inputs; K+2 input wires
G = sol['gates']; ns = f'PEqualNP.Outside.{NAME}'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, ins))}]⟩' for o, ins in G)
cases = ' | '.join(['rfl'] * len(G)) if G else ''
f1 = (f'''theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {cases} <;> simp''' if G else '''theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp [c1] at hg''')
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {K + 1 + max(len(G), 1)} }}

{f1}

end {ns}

theorem {ns} : {S} := by
  refine ⟨{ns}.c1, ⟨{sol['p']}, by decide⟩, ⟨{sol['q']}, by decide⟩, ⟨{sol['r']}, by decide⟩, {ns}.f1, by decide, by decide, by decide, ?_⟩
  decide
'''
open(out, 'w').write(src); print('wrote', out)
