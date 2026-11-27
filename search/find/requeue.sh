#!/bin/bash
# requeue.sh : once the current autorep jobs finish, relaunch every head-start failure with the retrying autorep.sh
cd /home/ubuntu/pnp_hard/search/find
while [ $(ps -eo args | grep -c "^/bin/bash ./autorep.sh\|^/bin/bash /home/ubuntu/pnp_hard/search/find/autorep.sh") -gt 1 ]; do sleep 5; done
python3 - <<'PY' > requeue.txt
import re
L = open('autorep.log').read().splitlines()
params = {}; failed = set(); done = set()
for l in L:
    m = re.search(r'(L-meta-\d+) n=(\d+) mask=(\d+) k=(\d+) :: \S+ \d+ SAT ', l)
    if m: params[m.group(1)] = (m.group(2), m.group(3), m.group(4))
    m = re.search(r'(L-meta-\d+) CLAIM FAILED: .*head start', l)
    if m: failed.add(m.group(1))
    m = re.search(r'(L-meta-\d+) (SUBMITTED|retrying)', l)
    if m: done.add(m.group(1))
for i in sorted(failed - done):
    if i in params: print(i, *params[i])
PY
while read a b c d; do nohup ./autorep.sh $a $b $c $d >/dev/null 2>&1 & sleep 1; done < requeue.txt
echo "$(date -u +%T) requeued $(wc -l < requeue.txt) head-start steps for retry" >> autorep.log
