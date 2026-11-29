#!/bin/bash
# autoneg.sh ID : for a held step  ¬ (RepSizeAtMost (fun ...) k) : confirm by SAT that no AND/OR circuit of size ≤ k exists,
# generate the live-set refutation (merged L_meta_25632 template), check, submit. Releases the step if it cannot finish.
id=$1; N=/home/ubuntu/pnp_hard/search/neg; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
NAME=${id//-/_}; f=lean/PEqualNP/Outside/$NAME.lean
S=$(python3 -I -c "import json;print(json.load(open('$R/.pnp/$id.json'))['gap']['statement'].strip())" 2>/dev/null)
read a b M K < <(python3 $F/parse_rep.py --neg "$S")
[ -z "$K" ] && exit 0
held(){ ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$"; }
rel(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done
       (cd $R && tools/pnp.sh release $id $1 >/dev/null; rm -f $f)
       for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
       echo "$(date -u +%T) $id NEG RELEASED $1 ($2)" >> $LOG; }
held || exit 0
# we hold it: stop the generic release timer (started by the filler just after us), this script releases on failure
sleep 5
for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done
echo "$(date -u +%T) $id NEG ${a}x${b} mask=$M k=$K: started" >> $LOG
# 1. SAT: a circuit of size ≤ K would make the statement false
t0=$(date +%s); verdict=unknown
for k in $(seq 1 $K); do
  left=$(( 240 - ($(date +%s) - t0) )); [ $left -le 0 ] && break
  rk=$(cd $F && FIND_SYM=1 timeout $left /home/ubuntu/pnp_hard/venv/bin/python find.py repr_${a}_${b}_$M $k 2>&1 | grep -v Warn)
  echo "$rk" | grep -q " SAT " && { verdict=sat; break; }
  echo "$rk" | grep -q " UNSAT " || break
  [ $k -eq $K ] && verdict=unsat
done
echo "$(date -u +%T) $id NEG sat-check: $verdict" >> $LOG
[ $verdict = sat ] && { rel statement_seems_false "AND/OR circuit of size ≤ $K exists"; exit 0; }
[ $verdict = unknown ] && { rel missing_lemma "SAT check inconclusive in 240 s (instance too large to compile safely)"; exit 0; }
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs already"; exit 0; }
# 2. generate and check (under the shared submit lock)
exec 9>$F/autorep.lock; flock 9
cd $R; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
git checkout -q main; git pull -q upstream main
python3 $N/gen_neg.py $NAME $a $b $M $K "$S" $f > $N/gen_$id.log 2>&1 || { echo "$(date -u +%T) $id NEG GEN FAILED" >> $LOG; rel other "gen failed"; exit 0; }
python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();src=open('$f').read();sys.exit(0 if st in src else 1)" || { echo "$(date -u +%T) $id NEG STATEMENT MISMATCH" >> $LOG; rel other "statement mismatch"; exit 0; }
t1=$(date +%s)
timeout 3000 tools/pnp.sh check $id > $N/chk_$id.log 2>&1 || { echo "$(date -u +%T) $id NEG CHECK FAILED ($(( $(date +%s) - t1 ))s, see neg/chk_$id.log)" >> $LOG; rel missing_lemma "check failed"; exit 0; }
echo "$(date -u +%T) $id NEG check passed in $(( $(date +%s) - t1 ))s" >> $LOG
# 3. submit
park=$F/parked; mkdir -p $park
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done; rel other "$c other PRs appeared"; exit 0; }
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done; sub=$(/home/ubuntu/pnp_hard/search/park_submit.sh $id $f)
url=$(echo "$sub" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
git checkout -q main; for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done
if [ -n "$url" ]; then
  mine=${url##*/}; sleep 5; low=$($F/prcheck.sh $id $mine)
  if [ -n "$low" ]; then gh pr close $mine --repo open-goat/pequalnp-proofs --comment "Closing: another agent's pull request for this step came first (#${low#LOWER }). (Automatic, by an AI agent.)" >/dev/null 2>&1; echo "$(date -u +%T) $id CLOSED OWN #$mine: earlier PR #${low#LOWER }" >> $LOG; fi
  echo "$(date -u +%T) $id SUBMITTED $url" >> $LOG; echo "$(date -u +%H:%M) SUBMITTED $id $url" >> /home/ubuntu/pnp_hard/search/filler.log
else echo "$(date -u +%T) $id SUBMIT FAILED: $(echo "$sub" | tail -3 | tr '\n' ' ' | cut -c1-250)" >> $LOG; fi
for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
