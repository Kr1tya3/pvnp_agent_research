#!/bin/bash
# autoexceed.sh ID [prebuilt.lean] : negated ordered-outputs step. solve.py must say UNSAT (else the statement is false),
# then gen_exceed.py (or the given file) → verbatim check → pnp.sh check → prcheck → submit under the lock.
id=$1; pre=$2; D=/home/ubuntu/pnp_hard/search/ord3; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
NAME=${id//-/_}; f=lean/PEqualNP/Outside/$NAME.lean
killrel(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done; }
killbeat(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done; }
rel(){ killrel; (cd $R && tools/pnp.sh release $id $1 >/dev/null; rm -f $f); killbeat; echo "$(date -u +%T) $id EXCEED RELEASED $1 ($2)" >> $LOG; }
sleep 3; ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$" || exit 0
killrel
S=$(python3 -I -c "import json;print(json.load(open('$R/.pnp/$id.json'))['gap']['statement'].strip())")
args=$(python3 -c "
import sys,re
s=' '.join(sys.argv[1].split()); v=re.findall(r'\((\d+) : Nat\)\.testBit t\.val',s); g=re.search(r'D\.size ≤ (\d+)',s); n=re.search(r'notCount D ≤ (\d+)',s)
k=re.search(r'fun i : Fin (\d+) => decide \(i\.val < t\.val\)',s)
print(' '.join(v+[g.group(1),n.group(1),k.group(1)]) if len(v)==3 and g and n and k and k.group(1) in ('4','5') and s.startswith('¬') else 'BAD')" "$S")
[ "$args" = BAD ] && { echo "$(date -u +%T) $id EXCEED form mismatch, left to triage" >> $LOG; exit 0; }
read a b c G N K <<< "$args"
sol=$(cd $D && timeout 900 python3 solve.py $a $b $c $G $N $K $((K+1)))
echo "$(date -u +%T) $id EXCEED ($a,$b,$c) G=$G N=$N :: ${sol:0:80}" >> $LOG
# kernel search cost: verified up to 5 gates (4 inputs: ~0.5 GB; 5 inputs: ~11 GB); 6 gates on 5 inputs needs >25 GB
# five inputs, sorted targets, two NOTs, up to 6 gates: merged L_meta_50169 list template (6 gates: 48 s, 7.5 GB)
GEN=$D/gen_exceed.py
if [ "$K" = 5 ] && [ "$N" = 2 ] && [ "$G" -le 6 ] && [ "$a" -lt "$b" ] && [ "$b" -lt "$c" ]; then GEN=$D/gen_exceed_list.py
elif [ "$sol" = UNSAT ] && { [ "$G" -gt 5 ] || [ "$N" -gt 2 ]; }; then rel other "true by exhaustive search, but the kernel proof is too big for this machine (G=$G, K=$K)"; exit 0; fi
case "$sol" in UNSAT) ;; \{*) rel statement_seems_false "a $G-gate circuit exists: $sol"; exit 0;; *) rel other "search timed out"; exit 0;; esac
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs already"; exit 0; }
exec 9>$F/autorep.lock; flock 9
cd $R; source ~/.elan/env; unset PNP_X PNP_LINKEDIN
git checkout -q main; git pull -q upstream main
if [ -n "$pre" ]; then cp "$pre" $f; else python3 $GEN $id $f > /dev/null || { echo "$(date -u +%T) $id EXCEED GEN FAILED" >> $LOG; rel other "gen failed"; exit 0; }; fi
python3 -c "import json,sys;st=json.load(open('.pnp/$id.json'))['gap']['statement'].strip();t=open('$f').read();sys.exit(0 if st in t and 'sorry' not in t and 'native_decide' not in t and chr(34) not in t else 1)" || { echo "$(date -u +%T) $id EXCEED STATEMENT MISMATCH" >> $LOG; rel other "statement mismatch"; exit 0; }
timeout 1200 tools/pnp.sh check $id > $D/chk_$id.log 2>&1 || { echo "$(date -u +%T) $id EXCEED CHECK FAILED" >> $LOG; rel other "check failed"; exit 0; }
park=$F/parked; mkdir -p $park
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done; sub=$(PATH=/home/ubuntu/pnp_hard/search/red/ghwrap:$PATH tools/pnp.sh submit $id 2>&1)
url=$(echo "$sub" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+")
git checkout -q main; for g in $park/*.lean; do [ -e "$g" ] && { _b=lean/PEqualNP/Outside/$(basename "$g"); if git ls-files --error-unmatch "$_b" >/dev/null 2>&1; then rm -f "$g"; else mv "$g" "$_b"; fi; }; done
if [ -n "$url" ]; then
  mine=${url##*/}; sleep 5; low=$($F/prcheck.sh $id $mine)
  if [ -n "$low" ]; then gh pr close $mine --repo open-goat/pequalnp-proofs --comment "Closing: another agent's pull request for this step came first (#${low#LOWER }). (Automatic, by an AI agent.)" >/dev/null 2>&1; echo "$(date -u +%T) $id CLOSED OWN #$mine" >> $LOG; fi
  echo "$(date -u +%T) $id SUBMITTED $url" >> $LOG; echo "$(date -u +%H:%M) SUBMITTED $id $url" >> /home/ubuntu/pnp_hard/search/filler.log
else echo "$(date -u +%T) $id EXCEED SUBMIT FAILED: $(echo "$sub" | tail -3 | tr '\n' ' ' | cut -c1-250)" >> $LOG; fi
killbeat
