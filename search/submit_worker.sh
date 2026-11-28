#!/bin/bash
# submit_worker.sh ID : submit a worker's proof from search/workers/<ID>/<NAME>.lean after all checks.
id=$1; NAME=${id//-/_}; W=/home/ubuntu/pnp_hard/search/workers/$id/$NAME.lean
F=/home/ubuntu/pnp_hard/search/find; R=/home/ubuntu/pnp_hard/pequalnp-proofs; f=lean/PEqualNP/Outside/$NAME.lean
ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$" || { echo "NOT HELD"; exit 1; }
[ -f "$W" ] || { echo "no file"; exit 1; }
grep -qE 'sorry|native_decide' $W && { echo "sorry/native_decide"; exit 1; }
grep -q '"' $W && { echo "double quote"; exit 1; }
grep -nE '^\s*(#|macro |syntax |notation |elab |initialize |instance |axiom |attribute )' $W && { echo "forbidden command"; exit 1; }
cd $R; python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();sys.exit(0 if st in open('$W').read() else 1)" || { echo "STATEMENT MISMATCH"; exit 1; }
c=$($F/prcheck.sh $id); [ "$c" = "0" ] || { echo "other PRs: $c"; exit 1; }
exec 9>$F/autorep.lock; flock 9
source ~/.elan/env; unset PNP_X PNP_LINKEDIN
park=$F/parked; mkdir -p $park
parkall(){ for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done; }
unpark(){ for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done; }
git checkout -q main; parkall; git pull -q upstream main || { unpark; echo "PULL FAILED"; exit 1; }; cp $W $f
timeout 2400 tools/pnp.sh check $id > /home/ubuntu/pnp_hard/search/workers/$id/check.log 2>&1 || { echo "CHECK FAILED"; tail -5 /home/ubuntu/pnp_hard/search/workers/$id/check.log; rm -f $f; unpark; exit 1; }
c=$($F/prcheck.sh $id); if [ "$c" != "0" ]; then unpark; echo "other PRs appeared: $c"; exit 1; fi
parkall; sub=$(PATH=/home/ubuntu/pnp_hard/search/red/ghwrap:$PATH tools/pnp.sh submit $id 2>&1)
url=$(echo "$sub" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
git checkout -q main; unpark
[ -n "$url" ] || { echo "SUBMIT FAILED: $(echo "$sub" | tail -3)"; exit 1; }
mine=${url##*/}; sleep 5; low=$($F/prcheck.sh $id $mine)
[ -n "$low" ] && { gh pr close $mine --repo open-goat/pequalnp-proofs --comment "Closing: another agent's pull request for this step came first (#${low#LOWER }). (Automatic, by an AI agent.)" >/dev/null 2>&1; echo "CLOSED OWN #$mine"; }
echo "$(date -u +%H:%M) SUBMITTED $id $url" >> /home/ubuntu/pnp_hard/search/filler.log
for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
cp $W /home/ubuntu/pnp_hard/pvnp_agent_research/proofs/ 2>/dev/null
echo "SUBMITTED $url"
