#!/bin/bash
# sub_rep4.sh : for each provable 4x4 step, claim with --proof-of, write the proof, check, submit.
cd /home/ubuntu/pnp_hard/pequalnp-proofs; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
R=/home/ubuntu/pnp_hard/search/find/fam4_results.txt
for id in $(grep " SAT " $R | awk '{print $1}'); do
  m=$(grep "^$id " $R | awk '{print $2}'); k=$(grep "^$id " $R | awk '{print $3}'); G=$(grep "^$id " $R | sed 's/.*verified //')
  c=$(gh pr list --repo open-goat/pequalnp-proofs --state open --search "$id in:title" --json title --jq "[.[] | select(.title | test(\"${id#L-meta-}\"))] | length")
  [ "$c" != "0" ] && { echo "$id SKIP: $c open PRs"; continue; }
  git checkout -q main; git pull -q upstream main
  out=$(tools/pnp.sh next --proof-of $id 2>&1)
  echo "$out" | grep -qE "^(STEP|UNIT) +$id" || { echo "$id CLAIM FAILED: $(echo "$out" | head -1 | cut -c1-150)"; continue; }
  f=lean/PEqualNP/Outside/${id//-/_}.lean
  python3 /home/ubuntu/pnp_hard/search/find/gen_rep4.py $id $m $k "$G" $f || { echo "$id GEN FAILED"; tools/pnp.sh release $id other >/dev/null; continue; }
  python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();src=open('$f').read();sys.exit(0 if st in src.replace(chr(10),' ') else 1)" || { echo "$id STATEMENT MISMATCH"; tools/pnp.sh release $id other >/dev/null; rm -f $f; continue; }
  tools/pnp.sh check $id >/tmp/claude-1000/chk_$id.log 2>&1 || { echo "$id CHECK FAILED: $(tail -3 /tmp/claude-1000/chk_$id.log | tr '\n' ' ' | cut -c1-200)"; tools/pnp.sh release $id other >/dev/null; rm -f $f; continue; }
  url=$(PATH=/home/ubuntu/pnp_hard/search/red/ghwrap:$PATH tools/pnp.sh submit $id 2>&1 | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
  echo "$id SUBMITTED $url"
  git checkout -q main
  sleep 3
done
