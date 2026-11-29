#!/bin/bash
# autos5.sh ID : Side-five table step. Positive: srch finds a program -> gen_pos.py -> check, submit; none -> release false.
# Negative ('no program'): srch finds a program -> release false; none -> release missing_lemma (no Lean refutation yet).
id=$1; D=/home/ubuntu/pnp_hard/search/s5; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
NAME=${id//-/_}; f=lean/PEqualNP/Outside/$NAME.lean; out=$D/out_$NAME.lean
killrel(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done; }
killbeat(){ for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done; }
rel(){ killrel; (cd $R && tools/pnp.sh release $id $1 >/dev/null; rm -f $f); killbeat; echo "$(date -u +%T) $id S5 RELEASED $1 ($2)" >> $LOG; }
echo "$(date -u +%T) $id S5 launched" >> $LOG
sleep 3; ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$" || exit 0
killrel
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs already"; exit 0; }
S=$(python3 -I -c "import json;print(json.load(open('$R/.pnp/$id.json'))['gap']['statement'].strip())")
T=$(echo "$S" | grep -oE 'Nat.testBit [0-9]+' | head -1 | awk '{print $2}'); K=$(echo "$S" | grep -oE 'gs.length ≤ [0-9]+' | head -1 | awk '{print $3}')
[ -n "$T" ] && [ -n "$K" ] || { rel other "statement form not parsed"; exit 0; }
res=$(cd $D && timeout 900 ./srch $T $K 2>&1 | tail -3)
case "$S" in "¬"*) neg=1;; *) neg=0;; esac
if echo "$res" | grep -q FOUND; then found=1; elif echo "$res" | grep -q NONE; then found=0; else rel other "search timed out"; exit 0; fi
echo "$(date -u +%T) $id S5 T=$T k=$K neg=$neg found=$found" >> $LOG
if [ $neg = 1 ]; then [ $found = 1 ] && rel statement_seems_false "a program within the bound exists" || rel missing_lemma "true by exhaustive search; no Lean refutation"; exit 0; fi
[ $found = 0 ] && { rel statement_seems_false "exhaustive search: no program within $K gates"; exit 0; }
cd $D; timeout 600 python3 gen_pos.py $id $out > $D/gen_$NAME.log 2>&1 || { rel other "gen failed"; exit 0; }
c=$($F/prcheck.sh $id); [ -n "$c" ] && [ "$c" != "0" ] && { rel other "$c other PRs appeared"; exit 0; }
mkdir -p /home/ubuntu/pnp_hard/search/workers/$id; cp $out /home/ubuntu/pnp_hard/search/workers/$id/$NAME.lean
r=$(/home/ubuntu/pnp_hard/search/submit_worker.sh $id 2>&1 | grep -v "Updating files" | tail -2 | tr '\n' ' ')
echo "$(date -u +%T) $id S5 submit: $r" >> $LOG
url=$(echo "$r" | grep -oE "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]+"); [ -n "$url" ] && echo "$(date -u +%T) $id SUBMITTED $url" >> $LOG
