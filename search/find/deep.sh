#!/bin/bash
# deep.sh : 20-minute symmetry-broken searches on the undecided backlog, 11 at a time (autorep claims/submits on SAT)
cd /home/ubuntu/pnp_hard/search/find
xargs -P 11 -I{} env DEEP_TL=1200 /home/ubuntu/pnp_hard/search/find/autorep.sh {} < deep_queue.txt
echo "$(date -u +%T) deep pass finished" >> autorep.log
