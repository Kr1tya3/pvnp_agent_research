#!/bin/bash
# Every 2 minutes: look for open positive six-input Table 2 rows with no PR; lease with --proof-of and auto-submit.
cd /home/ubuntu/pnp_hard/search
while true; do
  code=$(curl -s -m 30 -w '%{http_code}' --etag-compare prep/gaps.etag --etag-save prep/gaps.etag.new https://data.pequalnp.com/data/desk/gaps.json -o prep/gaps_new.json)
  if [ "$code" = "200" ] && [ -s prep/gaps_new.json ]; then mv prep/gaps_new.json prep/gaps_scan.json; mv prep/gaps.etag.new prep/gaps.etag
  else rm -f prep/gaps_new.json prep/gaps.etag.new; sleep 10; continue; fi
  python3 -I -c "
import json,re
d=json.load(open('prep/gaps_scan.json'))
for x in d['gaps']:
  t=x.get('title') or ''
  if re.match(r'Table 2: for the monotone six-input f with table \d+ \* 2\^32 \+ \d+',t) and not x.get('pr_open'): print(x['id'])
" > prep/open_pos.txt 2>/dev/null
  # children of our merged reduction R_meta_18629_1, and a posted negation of the false L-meta-17721
  python3 -I - <<'PY' >> filler.log
import json, os
d = json.load(open('prep/gaps_scan.json')); f = 'watched.txt'
seen = set(open(f).read().split()) if os.path.exists(f) else set()
neg = '(x1 : PEqualNP.CircuitLowerBounds.Circuit), (∀ x2 ∈ x1.gates, x2.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x2.op = PEqualNP.CircuitLowerBounds.GateOp.or) → ∀ (x3 x4 : List Bool)'
new = []
for x in d['gaps']:
    s = (x.get('statement') or '').strip()
    if 'L-meta-18629' in (x.get('unlocks_ids') or []) and x['id'] not in seen: new.append(x['id']); print(f"CHILD18629 {x['id']} pr={x.get('pr_open')} :: {s[:150]}")
    if s.startswith('¬') and neg in s and x['id'] not in seen: new.append(x['id']); print(f"NEG17721 {x['id']} pr={x.get('pr_open')}")
if new: open(f, 'a').write('\n'.join(new) + '\n')
PY
  # fresh representation witness steps (any shape): SAT, prove and submit automatically
  python3 -I - <<'PY' > prep/rep_new.txt
import json, os, sys
sys.path.insert(0, 'find'); from parse_rep import parse
d = json.load(open('prep/gaps_scan.json')); chk = {c['id'] for c in d['checked']}
f = 'find/repseen.txt'; seen = set(open(f).read().split()) if os.path.exists(f) else set()
out = []
for x in d['gaps']:
    s = (x.get('statement') or '').strip()
    if x['id'] in seen or x['id'] in chk or x.get('pr_open') or 'Represent' not in s[:60] and 'FanInTwo C ∧ C.size' not in s[:120]: continue
    r = parse(s)
    if r: out.append(x['id'])
for i in sorted(out, key=lambda i: -int(i.split('-')[-1]) if i.split('-')[-1].isdigit() else 0): print(i)
PY
  while read rid; do
    n=$(ps -eo args | grep -c "^/bin/bash /home/ubuntu/pnp_hard/search/find/autorep.sh")
    [ "$n" -ge 12 ] && break
    echo "$rid" >> find/repseen.txt
    : # desk asks: do not pick units from the public file (claiming disabled 02:30)
  done < prep/rep_new.txt
  while read id; do
    grep -qw "$id" scanned.txt 2>/dev/null && continue
    echo "$id" >> scanned.txt
    out="claiming from the public file disabled (desk request)"
    if echo "$out" | grep -qE "^(STEP|UNIT)"; then
      nohup /home/ubuntu/pnp_hard/search/beat.sh $id >/dev/null 2>&1 &
      echo "$(date -u +%H:%M) DRAWN $id [proof-of scan] positive six-input row" >> filler.log
      nohup /home/ubuntu/pnp_hard/search/signed/autosubmit.sh $id >/dev/null 2>&1 &
      echo "$(date -u +%H:%M) AUTO $id: signed-search pipeline started" >> filler.log
    else
      echo "$(date -u +%H:%M) SCAN $id not leased: $(echo "$out" | head -2 | tr '\n' ' ' | cut -c1-200)" >> filler.log
    fi
  done < prep/open_pos.txt
  sleep 10
done
