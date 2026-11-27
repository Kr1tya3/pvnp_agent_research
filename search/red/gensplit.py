#!/usr/bin/env python3
"""gensplit.py ID K out.lean POS NEG PROOF_NEG : split a step  ∀ (x1 : Circuit) ..., REST  into
   h1 : ∀ (x1 : Circuit), POS → REST      h2 : ∀ (x1 : Circuit), NEG → REST
POS/NEG mention x1; PROOF_NEG turns `h : ¬ POS` into NEG (a term using h)."""
import json, os, sys
ID, K, out, POS, NEG, PNEG = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6]
P = f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{ID}.json'
S = (json.load(open(P))['gap']['statement'] if os.path.exists(P) else
     next(x for x in json.load(open('/home/ubuntu/pnp_hard/search/prep/gaps.json'))['gaps'] if x['id'] == ID)['statement']).strip()
C = 'PEqualNP.CircuitLowerBounds.Circuit'
pre1, pre2 = f'∀ (x1 : {C}),', f'∀ (x1 : {C}) '
if S.startswith(pre1): rest = S[len(pre1):].strip()
elif S.startswith(pre2): rest = '∀ ' + S[len(pre2):].strip()
else: sys.exit('statement does not start with a single circuit binder x1')
h1 = f'∀ (x1 : {C}), {POS} → {rest}'; h2 = f'∀ (x1 : {C}), {NEG} → {rest}'
for h in (h1, h2): assert len(h) <= 1950, len(h)
name = 'R_' + ID[2:].replace('-', '_') + f'_{K}'
src = f'''import PEqualNP.Defs

theorem PEqualNP.Outside.{name}
    (h1 :
      {h1})
    (h2 :
      {h2}) :
    {S} := by
  intro x1
  by_cases h : {POS}
  · exact h1 x1 h
  · exact h2 x1 ({PNEG})
'''
open(out, 'w').write(src); print('wrote', out, name, len(h1), len(h2))
