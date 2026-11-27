#!/usr/bin/env python3
"""genred.py ID K out.lean : last-gate reduction for a step whose statement is ∀ (x1 : Circuit) ..., following the
merged R_meta_6043_1 pattern: the gate at index size - 1 is an AND, or it is not."""
import json, sys
ID, K, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
import os
P = f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{ID}.json'
if os.path.exists(P): S = json.load(open(P))['gap']['statement'].strip()
else: S = next(x for x in json.load(open('/home/ubuntu/pnp_hard/search/prep/gaps.json'))['gaps'] if x['id'] == ID)['statement'].strip()
C = 'PEqualNP.CircuitLowerBounds.Circuit'
pre1, pre2 = f'∀ (x1 : {C}),', f'∀ (x1 : {C}) '
if S.startswith(pre1): rest = S[len(pre1):].strip()
elif S.startswith(pre2): rest = '∀ ' + S[len(pre2):].strip()
else: sys.exit('statement does not start with a single circuit binder x1')
op = '(PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op'
A = 'PEqualNP.CircuitLowerBounds.GateOp.and'
h1 = f'∀ (x1 : {C}), {op} = {A} → {rest}'
h2 = f'∀ (x1 : {C}), {op} ≠ {A} → {rest}'
for h in (h1, h2): assert len(h) <= 1900, len(h)
name = 'R_' + ID[2:].replace('-', '_') + f'_{K}'
src = f'''import PEqualNP.Defs

-- Split on the gate at index size - 1: it is an AND, or it is not.
theorem PEqualNP.Outside.{name}
    (lastAnd :
      {h1})
    (lastNotAnd :
      {h2}) :
    {S} := by
  intro x1
  by_cases h : {op} = {A}
  · exact lastAnd x1 h
  · exact lastNotAnd x1 h
'''
open(out, 'w').write(src); print('wrote', out, name, 'hyp lengths', len(h1), len(h2))
