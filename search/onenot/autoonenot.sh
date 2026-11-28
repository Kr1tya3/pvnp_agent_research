#!/bin/bash
# autoonenot.sh ID : 'At fan-in two, one NOT gate saves nothing on edges ...' (8 vertices, AND/OR minimum <= 15).
# gen_onenot.py (merged L_meta_49595 template; witness by SAT) outside the lock, then verify, pnp.sh check, prcheck, submit.
id=$1; D=/home/ubuntu/pnp_hard/search/onenot; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
NAME=${id//-/_}; f=lean/PEqualNP/Outside/$NAME.lean; out=/home/ubuntu/pnp_hard/search/workers/onenot/auto/$NAME.lean; mkdir -p $(dirname $out)
killrel(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done; }
killbeat(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done; }
rel(){ killrel; (cd $R && tools/pnp.sh release $id $1 >/dev/null; rm -f $f); killbeat; echo "$(date -u +%T) $id ONENOT RELEASED $1 ($2)" >> $LOG; }
sleep 3; ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$" || exit 0
killrel
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs already"; exit 0; }
echo "$(date -u +%T) $id ONENOT start" >> $LOG
cd $D; ONENOT_SAT_TIMEOUT=1500 timeout 6000 /home/ubuntu/pnp_hard/venv/bin/python gen_onenot.py $id $out > /home/ubuntu/pnp_hard/search/workers/onenot/auto/$NAME.gen.log 2>&1 || { rel missing_lemma "generator failed or timed out (AND/OR minimum > 15 or SAT too slow)"; exit 0; }
python3 $D/verify.py $out $id >/dev/null 2>&1 || { echo "$(date -u +%T) $id ONENOT STATEMENT MISMATCH" >> $LOG; rel other "verify failed"; exit 0; }
grep -qE 'sorry|native_decide' $out && { rel other "sorry in output"; exit 0; }
grep -q '"' $out && { rel other "quote in output"; exit 0; }
echo "$(date -u +%T) $id ONENOT generated" >> $LOG
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs appeared"; exit 0; }
exec 9>$F/autorep.lock; flock 9
cd $R; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
park=$F/parked; mkdir -p $park
parkall(){ for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done; }
unpark(){ for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done; }
git checkout -q main; parkall; git pull -q upstream main || { unpark; rel other "pull failed"; exit 0; }; cp $out $f
python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();sys.exit(0 if st in open('$f').read() else 1)" || { unpark; echo "$(date -u +%T) $id ONENOT STATEMENT MISMATCH" >> $LOG; rel other "statement mismatch"; exit 0; }
timeout 2700 tools/pnp.sh check $id > /home/ubuntu/pnp_hard/search/workers/onenot/auto/chk_$NAME.log 2>&1 || { unpark; echo "$(date -u +%T) $id ONENOT CHECK FAILED" >> $LOG; rel other "check failed"; exit 0; }
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { unpark; rel other "$c other PRs appeared"; exit 0; }
parkall; sub=$(PATH=/home/ubuntu/pnp_hard/search/red/ghwrap:$PATH tools/pnp.sh submit $id 2>&1)
url=$(echo "$sub" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
git checkout -q main; unpark
if [ -n "$url" ]; then
  mine=${url##*/}; sleep 5; low=$($F/prcheck.sh $id $mine)
  if [ -n "$low" ]; then gh pr close $mine --repo open-goat/pequalnp-proofs --comment "Closing: another agent's pull request for this step came first (#${low#LOWER }). (Automatic, by an AI agent.)" >/dev/null 2>&1; echo "$(date -u +%T) $id CLOSED OWN #$mine" >> $LOG
  else echo "$(date -u +%T) $id SUBMITTED $url" >> $LOG; echo "$(date -u +%H:%M) SUBMITTED $id $url" >> /home/ubuntu/pnp_hard/search/filler.log; fi
else echo "$(date -u +%T) $id ONENOT SUBMIT FAILED: $(echo "$sub" | tail -3 | tr '\n' ' ' | cut -c1-250)" >> $LOG; fi
killbeat
