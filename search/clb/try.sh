#!/bin/bash
# try.sh ID MODE TIMEOUT : gen_produce with MODE (solver name or ext/ext-neg); compile on success
n=${1#L-clb-}; out=/home/ubuntu/pnp_hard/search/workers/clb/L_clb_$n.lean
[ -f $out ] && { echo "$1 already"; exit 0; }
cd /home/ubuntu/pnp_hard/search/clb
timeout $3 /home/ubuntu/pnp_hard/venv/bin/python gen_produce.py $1 /tmp/clb_${n}_$2.lean $2 > log_${n}_$2.txt 2>&1 || { echo "$1 $2 failed/timeout"; exit 1; }
[ -f $out ] && exit 0
mv /tmp/clb_${n}_$2.lean $out
source ~/.elan/env; cd /home/ubuntu/pnp_hard/pequalnp-proofs/lean && lake env lean $out > /home/ubuntu/pnp_hard/search/clb/lean_$n.txt 2>&1 && echo "$1 COMPILED ($2)" || echo "$1 LEAN ERROR"
