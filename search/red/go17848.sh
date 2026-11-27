#!/bin/bash
# At 07:04:30 UTC: free the slots, claim L-meta-17848 with --proof-of, check and submit the last-gate reduction.
exec >> /home/ubuntu/pnp_hard/search/red/go17848.log 2>&1
cd /home/ubuntu/pnp_hard/pequalnp-proofs; source ~/.elan/env
while [ "$(date -u +%H%M%S)" \< "070430" ]; do sleep 10; done
echo "$(date -u +%T) releasing L-meta-2592"
tools/pnp.sh release L-meta-2592 missing_lemma | grep -o '"reason": "[a-z_]*"'
for p in $(ps -eo pid,args | awk '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4=="L-meta-2592" {print $1}'); do kill $p; done
rm -f lean/PEqualNP/Outside/L_meta_2592.lean lean/PEqualNP/Outside/R_meta_2592_1.lean
for i in $(seq 1 30); do pgrep -f "^/bin/bash /home/ubuntu/pnp_hard/search/delayed_release.sh L-meta-9766" >/dev/null || break; sleep 10; done
echo "$(date -u +%T) slots: $(ps -eo args | grep -c '^bash /home/ubuntu/pnp_hard/search/beat.sh L-')"
git checkout -q main; git pull -q upstream main
out=$(tools/pnp.sh next --proof-of L-meta-17848 2>&1); echo "$out" | head -4
echo "$out" | grep -qE '^STEP +L-meta-17848' || { echo "CLAIM FAILED"; exit 1; }
nohup /home/ubuntu/pnp_hard/search/beat.sh L-meta-17848 >/dev/null 2>&1 &
rm -f lean/PEqualNP/Outside/L_meta_17848.lean
cp /home/ubuntu/pnp_hard/search/red/R_meta_17848_1.lean lean/PEqualNP/Outside/R_meta_17848_1.lean
python3 - <<'PY'
import json
p = '.pnp/L-meta-17848.json'; d = json.load(open(p))
st = d['gap']['statement'].strip(); src = open('lean/PEqualNP/Outside/R_meta_17848_1.lean').read()
print('reductions_open', d.get('reductions_open'), 'statement in file:', st in src)
d['gap']['file'] = 'lean/PEqualNP/Outside/R_meta_17848_1.lean'; json.dump(d, open(p, 'w'))
PY
tools/pnp.sh check L-meta-17848 || { echo "CHECK FAILED"; exit 1; }
unset PNP_X PNP_LINKEDIN
tools/pnp.sh submit L-meta-17848 && echo "SUBMITTED L-meta-17848"
git checkout -q main
echo "$(date -u +%T) done"
