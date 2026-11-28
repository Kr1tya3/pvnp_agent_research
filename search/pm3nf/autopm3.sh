#!/bin/bash
# autopm3.sh ID : PM3 normal-form shard. Negative ("no ... circuit of at most k ≤ 12 gates") → proof from the merged
# pm3_lower template (13 ≤ size), check, submit. Positive ("some ... at most k ≤ 12") → release statement_seems_false.
id=$1; D=/home/ubuntu/pnp_hard/search/pm3nf; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
NAME=${id//-/_}; f=lean/PEqualNP/Outside/$NAME.lean
held(){ ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$"; }
killrel(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done; }
rel(){ killrel; (cd $R && tools/pnp.sh release $id $1 >/dev/null; rm -f $f)
       for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
       echo "$(date -u +%T) $id PM3 RELEASED $1 ($2)" >> $LOG; }
sleep 5; held || exit 0
S=$(python3 -I -c "import json;print(json.load(open('$R/.pnp/$id.json'))['gap']['statement'].strip())")
kind=$(python3 - "$S" <<'PY'
import sys, re
s = ' '.join(sys.argv[1].split())
PM3 = '((x 0 && x 4 && x 8) || (x 0 && x 5 && x 7) || (x 1 && x 3 && x 8) || (x 1 && x 5 && x 6) || (x 2 && x 3 && x 7) || (x 2 && x 4 && x 6))'
core = r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ \(∀ x : Fin 9 → Bool, C\.eval \(List\.ofFn x\) = ' + re.escape(PM3) + r'\) ∧'
m = re.match(r'^\(?¬ \(' + core, s)
if m and int(m.group(1)) <= 12: print('NEG'); sys.exit()
m = re.match(r'^' + core, s)
if m and int(m.group(1)) <= 12: print('POS'); sys.exit()
print('OTHER')
PY
)
echo "$(date -u +%T) $id PM3 shard: $kind" >> $LOG
case $kind in
  POS) rel statement_seems_false "no fan-in-two circuit with at most 12 gates computes PM3 (merged pm3_lower: 13 ≤ size)"; exit 0;;
  NEG) ;;
  *) exit 0;;   # leave it to the filler's release timer
esac
killrel
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs already"; exit 0; }
exec 9>$F/autorep.lock; flock 9
cd $R; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
git checkout -q main; git pull -q upstream main
python3 $D/gen_pm3nf.py $NAME "$S" $f > $D/gen_$id.log 2>&1 || { echo "$(date -u +%T) $id PM3 GEN FAILED" >> $LOG; rel other "gen failed"; exit 0; }
python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();sys.exit(0 if st in open('$f').read() else 1)" || { echo "$(date -u +%T) $id PM3 STATEMENT MISMATCH" >> $LOG; rel other "statement mismatch"; exit 0; }
timeout 2400 tools/pnp.sh check $id > $D/chk_$id.log 2>&1 || { echo "$(date -u +%T) $id PM3 CHECK FAILED (see pm3nf/chk_$id.log)" >> $LOG; rel other "check failed"; exit 0; }
park=$F/parked; mkdir -p $park
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done; rel other "$c other PRs appeared"; exit 0; }
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done; sub=$(PATH=/home/ubuntu/pnp_hard/search/red/ghwrap:$PATH tools/pnp.sh submit $id 2>&1)
url=$(echo "$sub" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
git checkout -q main; for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done
if [ -n "$url" ]; then
  mine=${url##*/}; sleep 5; low=$($F/prcheck.sh $id $mine)
  if [ -n "$low" ]; then gh pr close $mine --repo open-goat/pequalnp-proofs --comment "Closing: another agent's pull request for this step came first (#${low#LOWER }). (Automatic, by an AI agent.)" >/dev/null 2>&1; echo "$(date -u +%T) $id CLOSED OWN #$mine: earlier PR #${low#LOWER }" >> $LOG; fi
  echo "$(date -u +%T) $id SUBMITTED $url" >> $LOG; echo "$(date -u +%H:%M) SUBMITTED $id $url" >> /home/ubuntu/pnp_hard/search/filler.log
else echo "$(date -u +%T) $id PM3 SUBMIT FAILED: $(echo "$sub" | tail -3 | tr '\n' ' ' | cut -c1-250)" >> $LOG; fi
for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
