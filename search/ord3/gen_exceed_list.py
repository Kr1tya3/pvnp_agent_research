#!/usr/bin/env python3
"""gen_exceed_list.py ID out.lean : five-input negated ordered-outputs proof from the merged L_meta_50169 template
(list-based unreachability search with a missing-target cut, by decide +kernel). Needs a < b < c and NOT budget 2."""
import sys, json, re, os
ID, out = sys.argv[1], sys.argv[2]
S = json.load(open(f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{ID}.json'))['gap']['statement'].strip()
s = ' '.join(S.split())
v = list(map(int, re.findall(r'\((\d+) : Nat\)\.testBit t\.val', s)))
g = re.search(r'D\.size ≤ (\d+)', s); n = re.search(r'notCount D ≤ (\d+)', s)
ok = (len(v) == 3 and g and n and n.group(1) == '2' and v[0] < v[1] < v[2] < 64
      and s.startswith('¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),')
      and 'fun i : Fin 5 => decide (i.val < t.val)' in s and '∀ t : Fin 6,' in s and 'ReadsBack 7 D' in s)
if not ok: sys.exit('form not supported by the list template')
NAME = ID.replace('-', '_')
head = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exceed_tmpl_list5.lean')).read().replace('@NAME@', NAME)
tail = (f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 40000000 in\ntheorem PEqualNP.Outside.{NAME} : {S} :=\n'
        f'  PEqualNP.Outside.{NAME}_aux.final {g.group(1)} {v[0]} {v[1]} {v[2]} (by decide +kernel)\n')
t = head + tail
assert chr(34) not in t
open(out, 'w').write(t); print('wrote', out)
