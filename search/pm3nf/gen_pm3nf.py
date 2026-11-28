#!/usr/bin/env python3
"""gen_pm3nf.py NAME STATEMENT out.lean : prove a negative PM3 normal-form shard
  ¬ (∃ C, FanInTwo C ∧ C.size ≤ k ∧ (∀ x, C.eval … = PM3 x) ∧ …)  with k ≤ 12
from the merged L_meta_27307 lemma pm3_lower (every fan-in-two circuit computing 3×3 perfect matching has ≥ 13 gates)."""
import sys, re
NAME, S, out = sys.argv[1], sys.argv[2].strip(), sys.argv[3]
PM3 = '((x 0 && x 4 && x 8) || (x 0 && x 5 && x 7) || (x 1 && x 3 && x 8) || (x 1 && x 5 && x 6) || (x 2 && x 3 && x 7) || (x 2 && x 4 && x 6))'
body = ' '.join(S.split())
m = re.match(r'^\(?¬ \(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ \(∀ x : Fin 9 → Bool, C\.eval \(List\.ofFn x\) = ' + re.escape(PM3) + r'\) ∧', body)
assert m and int(m.group(1)) <= 12, 'not a negative PM3 shard with size bound <= 12'
src = open('/home/ubuntu/pnp_hard/search/pm3nf/t27307.lean').read().split('\n')
end = next(i for i, l in enumerate(src) if l.startswith('end PEqualNP.Outside.L_meta_27307'))
lib = '\n'.join(src[:end + 1]).replace('L_meta_27307', NAME)
lib = lib.replace('-- ', '-- ', 1)
proof = f'''

theorem PEqualNP.Outside.{NAME} : {S} := by
  rintro ⟨C, fan, small, computes, _⟩
  have large := PEqualNP.Outside.{NAME}.pm3_lower C fan computes
  omega
'''
open(out, 'w').write(lib + proof)
print('wrote', out, 'bound', m.group(1))
