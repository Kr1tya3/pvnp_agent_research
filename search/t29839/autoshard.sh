#!/bin/bash
# autoshard.sh ID GI WI : 7-cycle edge shard "10 gates: some circuit reads x_0 only via an OR at gate GI with wire WI, ..."
# Exact SAT (find.py FIND_DEGEN FIND_ANYOUT FIND_EXTRA). UNSAT -> release statement_seems_false. SAT -> log for a hand-written proof.
id=$1; GI=$2; WI=$3; F=/home/ubuntu/pnp_hard/search/find; LOG=$F/autorep.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
S=$(python3 -c "import json;print(json.load(open('$R/.pnp/$id.json'))['gap']['statement'])")
# guard: the statement must be exactly the family checked (gate index, wire, 7-cycle function, size 10)
echo "$S" | grep -q "i.val = $GI ∧ PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 10 ∧ (∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = ((x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) || (x 3 && x 4) || (x 4 && x 5) || (x 5 && x 6) || (x 6 && x 0)))" || { echo "$(date -u +%T) $id SHARD form mismatch, left to triage" >> $LOG; exit 0; }
echo "$S" | grep -q "$WI ∈ (C.gates.get i).inputs ∧ $WI ≠ 0 ∧ $WI < 7 + i.val ∧ ∃ x : Fin 7 → Bool, x 0 = false ∧ x 1 = false ∧ x 6 = false ∧ (C.wires (List.ofFn x)).getD $WI false = true$" || { echo "$(date -u +%T) $id SHARD tail mismatch, left to triage" >> $LOG; exit 0; }
echo "$S" | grep -q "(C.gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ (C.gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ i.val < k.val ∧ 7 + i.val ∈ (C.gates.get k).inputs" || { echo "$(date -u +%T) $id SHARD op mismatch, left to triage" >> $LOG; exit 0; }
for p in $(ps -eo pid,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1}'); do kill $p; done
T=340282366920913052021948652390164527304
r=$(cd $F && GI=$GI WI=$WI FIND_DEGEN=1 FIND_ANYOUT=1 FIND_EXTRA=/home/ubuntu/pnp_hard/search/t29839/extra.py timeout 900 /home/ubuntu/pnp_hard/venv/bin/python find.py tabf_7_$T 10 2>&1 | grep -v Warn)
echo "$(date -u +%T) $id SHARD gate=$GI wire=$WI :: $(echo "$r" | head -1)" >> $LOG
if echo "$r" | grep -q " UNSAT "; then
  (cd $R && tools/pnp.sh release $id statement_seems_false >/dev/null; rm -f lean/PEqualNP/Outside/${id//-/_}.lean)
  for p in $(ps -eo pid,args | awk -v I=$id '$2=="bash" && $3=="/home/ubuntu/pnp_hard/search/beat.sh" && $4==I {print $1}'); do kill $p; done
  echo "$(date -u +%T) $id SHARD RELEASED statement_seems_false" >> $LOG
elif echo "$r" | grep -q " SAT "; then
  echo "$(date -u +%T) $id SHARD SAT FOUND $(echo "$r" | grep -E '^(verified|output)' | tr '\n' ' ')" >> $LOG
else
  (cd $R && tools/pnp.sh release $id missing_lemma >/dev/null); echo "$(date -u +%T) $id SHARD undecided, released" >> $LOG
fi
