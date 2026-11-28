#!/bin/bash
# autoord3.sh ID : "Three ordered outputs a, b, c fit G gates with at most N NOTs" (thermometer inputs, Fin 5 rows).
# Exhaustive search (solve.py): SAT → proof (gen.py), check, submit; UNSAT → release statement_seems_false.
id=$1; D=/home/ubuntu/pnp_hard/search/ord3; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
NAME=${id//-/_}; f=lean/PEqualNP/Outside/$NAME.lean
held(){ ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$"; }
killrel(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done; }
rel(){ killrel; (cd $R && tools/pnp.sh release $id $1 >/dev/null; rm -f $f)
       for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
       echo "$(date -u +%T) $id ORD3 RELEASED $1 ($2)" >> $LOG; }
sleep 3; held || exit 0
S=$(python3 -I -c "import json;print(json.load(open('$R/.pnp/$id.json'))['gap']['statement'].strip())")
args=$(python3 - "$S" <<'PY'
import sys, re
s = ' '.join(sys.argv[1].split())
v = re.findall(r'\((\d+) : Nat\)\.testBit t\.val', s)
g = re.search(r'D\.size ≤ (\d+)', s); n = re.search(r'notCount D ≤ (\d+)', s)
def form(k): return len(v) == 3 and g and n and f'fun i : Fin {k} => decide (i.val < t.val)' in s and f'∀ t : Fin {k+1},' in s and '++ [false,true]' in s and f'ReadsBack {k+2} D' in s and f'(p q r : Fin ({k+2}+D.size))' in s
K = 4 if form(4) else 5 if form(5) else None
print(' '.join(v + [g.group(1), n.group(1), str(K)]) if K else 'BAD')
PY
)
[ "$args" = BAD ] && { echo "$(date -u +%T) $id ORD3 form mismatch, left to triage" >> $LOG; exit 0; }
read a b c G N K <<< "$args"
killrel
sol=$(cd $D && timeout 900 python3 solve.py $a $b $c $G $N $K $((K+1)))
echo "$(date -u +%T) $id ORD3 ($a,$b,$c) G=$G N=$N :: $sol" >> $LOG
case "$sol" in
  UNSAT) rel statement_seems_false "exhaustive search: no $G-gate circuit with <= $N NOTs"; exit 0;;
  \{*) ;;
  *) rel other "search timed out"; exit 0;;
esac
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs already"; exit 0; }
exec 9>$F/autorep.lock; flock 9
cd $R; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
git checkout -q main; git pull -q upstream main
python3 $D/gen.py $NAME "$S" "$sol" $f $K > /dev/null || { rel other "gen failed"; exit 0; }
python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();sys.exit(0 if st in open('$f').read() else 1)" || { echo "$(date -u +%T) $id ORD3 STATEMENT MISMATCH" >> $LOG; rel other "statement mismatch"; exit 0; }
timeout 1200 tools/pnp.sh check $id > $D/chk_$id.log 2>&1 || { echo "$(date -u +%T) $id ORD3 CHECK FAILED" >> $LOG; rel other "check failed"; exit 0; }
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
else echo "$(date -u +%T) $id ORD3 SUBMIT FAILED: $(echo "$sub" | tail -3 | tr '\n' ' ' | cut -c1-250)" >> $LOG; fi
for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
