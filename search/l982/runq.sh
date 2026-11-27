#!/usr/bin/env bash
# runq.sh <shard>: run one L-meta-982 shard with the fixed program, log to runs/shard<k>.log
k=$1; cd /home/ubuntu/pnp_hard/search/l982
t=10800; case $k in 11|13|15|17|18|19|20|21|23|24|25) t=21600;; esac
timeout $t /home/ubuntu/pnp_hard/venv/bin/python -I l982_shard.py $k > runs/shard$k.log 2>&1
echo "$(date -u +%H:%M:%S) shard $k exit $? : $(grep -hE '^(EXHAUSTED|FOUND)' runs/shard$k.log | cut -c1-120)" >> runs/summary.txt
