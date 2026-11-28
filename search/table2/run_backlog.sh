#!/bin/bash
# run_backlog.sh : run autot2.sh on each held Table 2 step in table2/backlog.txt, one after another.
for id in $(cat /home/ubuntu/pnp_hard/search/table2/backlog.txt); do
  /home/ubuntu/pnp_hard/search/table2/autot2.sh $id >> /home/ubuntu/pnp_hard/search/table2/runs/autot2.err 2>&1
done
