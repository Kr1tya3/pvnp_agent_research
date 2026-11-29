#!/bin/bash
# autorep.sh ID : for a representation witness step (any shape, AND/OR or AND/OR/NOT), SAT-find the circuit;
# if found and no PR is open: claim with --proof-of, write the proof, check, submit. If UNSAT and held: release as false.
id=$1; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
S=$(python3 -I -c "
import json,os,sys
p='$R/.pnp/$id.json'
if os.path.exists(p): print(json.load(open(p))['gap']['statement'].strip())
else: print(next(x for x in json.load(open('/home/ubuntu/pnp_hard/search/prep/gaps_scan.json'))['gaps'] if x['id']=='$id')['statement'].strip())" 2>/dev/null)
read a b M K KIND < <(python3 $F/parse_rep.py "$S")
[ -z "$KIND" ] && exit 0
spec=repr_${a}_${b}_$M; { [ "$KIND" = FULL ] || [ "$KIND" = FULLRB ]; } && spec=reprf_${a}_${b}_$M; [ "$KIND" = TWOLIT ] && spec=twolit_${a}_$M; [ "$KIND" = TWOLITM ] && spec=twolitm_${a}_$M
case "$KIND" in NOTQ*) spec=reprf_${a}_${b}_$M; export FIND_MAXNOT=${KIND#NOTQ};; esac
held(){ ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$"; }
TL=${DEEP_TL:-60}; held && [ -z "$DEEP_TL" ] && TL=300
# symmetry-broken search (no dead gates, canonical order), sizes 1..K within the time budget
r=""; t0=$(date +%s)
for k in $(seq 1 $K); do
  left=$(( TL - ($(date +%s) - t0) )); [ $left -le 0 ] && { r=""; break; }
  rk=$(cd $F && FIND_SYM=1 timeout $left /home/ubuntu/pnp_hard/venv/bin/python find.py $spec $k 2>&1 | grep -v Warn)
  if echo "$rk" | grep -q " SAT "; then r="$rk"; break; fi
  echo "$rk" | grep -q " UNSAT " || { r=""; break; }
  [ $k -eq $K ] && r="$spec $K UNSAT (all sizes 1..$K)"
done
echo "$(date -u +%T) $id ${a}x${b} $KIND mask=$M k=$K :: $(echo "$r" | head -1)" >> $LOG
if ! echo "$r" | grep -q " SAT "; then
  if echo "$r" | grep -q " UNSAT " && held; then
    for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done
    (cd $R && tools/pnp.sh release $id statement_seems_false >/dev/null && rm -f lean/PEqualNP/Outside/${id//-/_}.lean)
    for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
    echo "$(date -u +%T) $id RELEASED statement_seems_false (UNSAT at $K)" >> $LOG
  fi
  exit 0
fi
G=$(echo "$r" | grep '^verified' | sed 's/^verified //')
exec 9>$F/autorep.lock; flock 9
cd $R; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
c=$($F/prcheck.sh $id)
[ -n "$c" ] && [ "$c" != "0" ] && { echo "$(date -u +%T) $id SKIP: $c other PRs already" >> $LOG; exit 0; }
git checkout -q main; git pull -q upstream main
out=$(tools/pnp.sh next --proof-of $id 2>&1); echo "$out" | grep -qE "^(STEP|UNIT) +$id" || { sleep 20; out=$(tools/pnp.sh next --proof-of $id 2>&1); }   # retry once: transient desk errors
if ! echo "$out" | grep -qE "^(STEP|UNIT) +$id"; then echo "$(date -u +%T) $id CLAIM FAILED: $(echo "$out" | head -1 | cut -c1-150)" >> $LOG; exit 0; fi
held || nohup /home/ubuntu/pnp_hard/search/beat.sh $id >/dev/null 2>&1 &
f=lean/PEqualNP/Outside/${id//-/_}.lean
case "$KIND" in NOTQ*) python3 $F/gen_notq.py $id "$S" $a $b "$G" $f;; *) python3 $F/gen_rep.py $id "$S" $a $b $M $KIND "$G" $f;; esac || { echo "$(date -u +%T) $id GEN FAILED" >> $LOG; exit 0; }
python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();src=open('$f').read();sys.exit(0 if st in src else 1)" || { echo "$(date -u +%T) $id STATEMENT MISMATCH" >> $LOG; tools/pnp.sh release $id other >/dev/null; rm -f $f; exit 0; }
tools/pnp.sh check $id > $F/chk_$id.log 2>&1 || { echo "$(date -u +%T) $id CHECK FAILED" >> $LOG; exit 0; }
park=$F/parked; mkdir -p $park
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { echo "$(date -u +%T) $id SKIP at submit: $c other PRs appeared" >> $LOG; for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done; tools/pnp.sh release $id other >/dev/null; rm -f $f; exit 0; }
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done; sub=$(/home/ubuntu/pnp_hard/search/park_submit.sh $id $f)
url=$(echo "$sub" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
git checkout -q main; for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done
if [ -n "$url" ]; then
  mine=${url##*/}; sleep 5; low=$($F/prcheck.sh $id $mine)
  if [ -n "$low" ]; then gh pr close $mine --repo open-goat/pequalnp-proofs --comment "Closing: another agent's pull request for this step came first (#${low#LOWER }). (Automatic, by an AI agent.)" >/dev/null 2>&1; echo "$(date -u +%T) $id CLOSED OWN #$mine: earlier PR #${low#LOWER }" >> $LOG; fi
  echo "$(date -u +%T) $id SUBMITTED $url" >> $LOG; echo "$(date -u +%H:%M) SUBMITTED $id $url" >> /home/ubuntu/pnp_hard/search/filler.log
else echo "$(date -u +%T) $id SUBMIT FAILED: $(echo "$sub" | tail -3 | tr '\n' ' ' | cut -c1-250)" >> $LOG; fi
for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
