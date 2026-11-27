#!/bin/bash
# autosubmit.sh L-meta-NNNN : generate the signed-search proof for a held positive six-input Table 2 row, check, submit.
ID=$1; NAME=${ID//-/_}
LOG=/home/ubuntu/pnp_hard/search/signed/auto_$ID.log
cd /home/ubuntu/pnp_hard/pequalnp-proofs || exit 1
exec >> $LOG 2>&1
echo "$(date -u +%H:%M:%S) start $ID"
title=$(python3 -c "import json;print(json.load(open('.pnp/$ID.json'))['gap']['title'])")
read A B < <(echo "$title" | sed -E 's/.*table ([0-9]+) \* 2\^32 \+ ([0-9]+).*/\1 \2/')
echo "table A=$A B=$B"
FILE=lean/PEqualNP/Outside/$NAME.lean
/home/ubuntu/pnp_hard/venv/bin/python -I /home/ubuntu/pnp_hard/search/signed/gen.py $NAME $A $B /home/ubuntu/pnp_hard/search/signed/$NAME.lean || { echo "GEN FAILED"; exit 2; }
# the statement must match the desk's exactly: compare the theorem line
python3 - "$ID" "/home/ubuntu/pnp_hard/search/signed/$NAME.lean" <<'EOF' || { echo "STATEMENT MISMATCH"; exit 3; }
import json, sys
st = json.load(open(f'.pnp/{sys.argv[1]}.json'))['gap']['statement'].strip()
src = open(sys.argv[2]).read()
ok = st in src.replace('\n', ' ')
print('statement found in file:', ok); sys.exit(0 if ok else 1)
EOF
cp /home/ubuntu/pnp_hard/search/signed/$NAME.lean $FILE
source ~/.elan/env
tools/pnp.sh check $ID || { echo "CHECK FAILED"; exit 4; }
unset PNP_X PNP_LINKEDIN
tools/pnp.sh submit $ID && echo "SUBMITTED $ID"
git checkout -q main
echo "$(date -u +%H:%M:%S) done"
