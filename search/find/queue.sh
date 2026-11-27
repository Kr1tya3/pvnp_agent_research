#!/bin/bash
# queue.sh "spec:size" ... : run find.py jobs, at most 15 at a time
cd /home/ubuntu/pnp_hard/search/find
for job in "$@"; do
  while [ $(ps -eo args | grep -c "^/home/ubuntu/pnp_hard/venv/bin/python find.py") -ge 15 ]; do sleep 20; done
  nohup nice -n 5 /home/ubuntu/pnp_hard/venv/bin/python find.py ${job%%:*} ${job##*:} > log_${job%%:*}_${job##*:}.txt 2>&1 &
  sleep 1
done
