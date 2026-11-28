#!/bin/bash
# autot2.sh ID : Table 2 row. gen_t2.py (merged L_meta_36232 template) with a monotone witness of at most 10 gates,
# found within the time limit; else release. Then verbatim check, pnp.sh check, prcheck, submit under the lock.
id=$1; D=/home/ubuntu/pnp_hard/search/table2; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
NAME=${id//-/_}; f=lean/PEqualNP/Outside/$NAME.lean; out=$D/runs/$NAME.lean; mkdir -p $D/runs
killrel(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done; }
killbeat(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done; }
rel(){ killrel; (cd $R && tools/pnp.sh release $id $1 >/dev/null; rm -f $f); killbeat; echo "$(date -u +%T) $id T2 RELEASED $1 ($2)" >> $LOG; }
sleep 3; ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$" || exit 0
killrel
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs already"; exit 0; }
echo "$(date -u +%T) $id T2 start" >> $LOG
# generation runs outside the lock; witness search capped at 10 gates and 20 min
timeout 1500 /home/ubuntu/pnp_hard/venv/bin/python -I $D/gen_t2.py $id $out --kmax 10 > $D/runs/$NAME.gen.log 2>&1 || { rel missing_lemma "no monotone witness <= 10 gates within 25 min"; exit 0; }
echo "$(date -u +%T) $id T2 generated ($(grep -m1 'witness size' $D/runs/$NAME.gen.log | cut -c1-60))" >> $LOG
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs appeared"; exit 0; }
exec 9>$F/autorep.lock; flock 9
cd $R; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
git checkout -q main; git pull -q upstream main; cp $out $f
python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();t=open('$f').read();sys.exit(0 if st in t and 'sorry' not in t and 'native_decide' not in t and chr(34) not in t else 1)" || { echo "$(date -u +%T) $id T2 STATEMENT MISMATCH" >> $LOG; rel other "statement mismatch"; exit 0; }
timeout 1800 tools/pnp.sh check $id > $D/runs/chk_$NAME.log 2>&1 || { echo "$(date -u +%T) $id T2 CHECK FAILED" >> $LOG; rel other "check failed"; exit 0; }
park=$F/parked; mkdir -p $park
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done; rel other "$c other PRs appeared"; exit 0; }
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done; sub=$(PATH=/home/ubuntu/pnp_hard/search/red/ghwrap:$PATH tools/pnp.sh submit $id 2>&1)
url=$(echo "$sub" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
git checkout -q main; for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done
if [ -n "$url" ]; then
  mine=${url##*/}; sleep 5; low=$($F/prcheck.sh $id $mine)
  if [ -n "$low" ]; then gh pr close $mine --repo open-goat/pequalnp-proofs --comment "Closing: another agent's pull request for this step came first (#${low#LOWER }). (Automatic, by an AI agent.)" >/dev/null 2>&1; echo "$(date -u +%T) $id CLOSED OWN #$mine" >> $LOG; fi
  echo "$(date -u +%T) $id SUBMITTED $url" >> $LOG; echo "$(date -u +%H:%M) SUBMITTED $id $url" >> /home/ubuntu/pnp_hard/search/filler.log
else echo "$(date -u +%T) $id T2 SUBMIT FAILED: $(echo "$sub" | tail -3 | tr '\n' ' ' | cut -c1-250)" >> $LOG; fi
killbeat
