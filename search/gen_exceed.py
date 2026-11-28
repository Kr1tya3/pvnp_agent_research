#!/usr/bin/env python3
"""gen_exceed.py ID out.lean : proof of a negated ordered-outputs step (no circuit of at most G fan-in-two gates
with at most N NOTs has wires carrying the 5-row patterns a, b, c on the thermometer inputs).
Fills exceed_template.lean (bounded exhaustive search over pattern sets, checked by decide in the kernel)."""
import sys, json, re, os
ID, out = sys.argv[1], sys.argv[2]
R = '/home/ubuntu/pnp_hard/pequalnp-proofs'
S = json.load(open(f'{R}/.pnp/{ID}.json'))['gap']['statement'].strip()
s = ' '.join(S.split())
v = re.findall(r'\((\d+) : Nat\)\.testBit t\.val', s)
g = re.search(r'D\.size ≤ (\d+)', s); n = re.search(r'notCount D ≤ (\d+)', s)
def form(k):  # k thermometer inputs, k+1 rows
    return (len(v) == 3 and g and n and s.startswith(f'¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin ({k+2}+D.size)),')
      and f'fun i : Fin {k} => decide (i.val < t.val)' in s and f'∀ t : Fin {k+1},' in s and '++ [false,true]' in s
      and f'ReadsBack {k+2} D' in s and 'FanInTwo D' in s)
K = 4 if form(4) else 5 if form(5) else None
if K is None: sys.exit('statement form mismatch')
a, b, c = map(int, v)
if max(a, b, c) >= 2 ** (K + 1): sys.exit('target value too large')
T = sorted(set([a, b, c]))
NAME = ID.replace('-', '_')
t = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exceed_template.lean' if K == 4 else 'exceed_template6.lean')).read()
t = (t.replace('@NAME@', NAME).replace('@TARGETS@', '[' + ', '.join(map(str, T)) + ']')
      .replace('@G@', g.group(1)).replace('@N@', n.group(1)).replace('@A@', str(a)).replace('@B@', str(b))
      .replace('@C@', str(c)).replace('@STATEMENT@', S))
assert '"' not in t
os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
open(out, 'w').write(t); print('wrote', out)
