#!/bin/bash
# autoclb.sh ID : L-clb step (4x4 mask and complement, two-output monotone circuit). gen_produce.py (SAT, sat2.py),
# 10 min. Produce + circuit found -> check, submit. Rule out + circuit found -> statement false, release. Otherwise release.
id=$1; D=/home/ubuntu/pnp_hard/search/clb; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
NAME=${id//-/_}; f=lean/PEqualNP/Outside/$NAME.lean; out=/home/ubuntu/pnp_hard/search/workers/clb/auto_$NAME.lean
killrel(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done; }
killbeat(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done; }
rel(){ killrel; (cd $R && tools/pnp.sh release $id $1 >/dev/null; rm -f $f); killbeat; echo "$(date -u +%T) $id CLB RELEASED $1 ($2)" >> $LOG; }
echo "$(date -u +%T) $id CLB launched" >> $LOG
sleep 3; ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$" || exit 0
killrel
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs already"; exit 0; }
S=$(python3 -I -c "import json;print(json.load(open('$R/.pnp/$id.json'))['gap']['statement'].strip())")
case "$S" in "¬"*) kind=ruleout;; *) kind=produce;; esac
cd $D; timeout 600 /home/ubuntu/pnp_hard/venv/bin/python gen_produce.py $id $out cadical195 > $D/auto_$NAME.log 2>&1; rc=$?
if [ $kind = ruleout ]; then
  if [ $rc = 0 ]; then rel statement_seems_false "a shared monotone circuit within the bound exists (SAT, checked in Python)"; else rel missing_lemma "no exhaustive refutation available"; fi; exit 0; fi
[ $rc = 0 ] && [ -s $out ] || { rel missing_lemma "no circuit found in 10 min"; exit 0; }
echo "$(date -u +%T) $id CLB generated" >> $LOG
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs appeared"; exit 0; }
exec 9>$F/autorep.lock; flock 9
cd $R; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
park=$F/parked; mkdir -p $park
parkall(){ for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done; }
unpark(){ for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done; }
git checkout -q main; parkall; git pull -q upstream main || { unpark; rel other "pull failed"; exit 0; }; cp $out $f
python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();t=open('$f').read();sys.exit(0 if st in t and 'sorry' not in t and 'native_decide' not in t and chr(34) not in t else 1)" || { unpark; echo "$(date -u +%T) $id CLB STATEMENT MISMATCH" >> $LOG; rel other "statement mismatch"; exit 0; }
timeout 1800 tools/pnp.sh check $id > $D/chk_$NAME.log 2>&1 || { unpark; echo "$(date -u +%T) $id CLB CHECK FAILED" >> $LOG; rel other "check failed"; exit 0; }
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { unpark; rel other "$c other PRs appeared"; exit 0; }
sub=$(/home/ubuntu/pnp_hard/search/park_submit.sh $id $f)
url=$(echo "$sub" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
git checkout -q main; unpark
if [ -n "$url" ]; then
  mine=${url##*/}; sleep 5; low=$($F/prcheck.sh $id $mine)
  if [ -n "$low" ]; then gh pr close $mine --repo open-goat/pequalnp-proofs --comment "Closing: another agent's pull request for this step came first (#${low#LOWER }). (Automatic, by an AI agent.)" >/dev/null 2>&1; echo "$(date -u +%T) $id CLOSED OWN #$mine" >> $LOG
  else echo "$(date -u +%T) $id SUBMITTED $url" >> $LOG; echo "$(date -u +%H:%M) SUBMITTED $id $url" >> /home/ubuntu/pnp_hard/search/filler.log; fi
else echo "$(date -u +%T) $id CLB SUBMIT FAILED: $(echo "$sub" | tail -3 | tr '\n' ' ' | cut -c1-250)" >> $LOG; fi
killbeat
