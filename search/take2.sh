#!/bin/bash
cd /home/ubuntu/pnp_hard/search
for id in L-meta-16786 L-meta-11017; do
  nohup /home/ubuntu/pnp_hard/search/beat.sh $id >/dev/null 2>&1 &
  echo "$(date -u +%H:%M) DRAWN $id [manual] False-side row, release in 5 min" >> filler.log
  nohup ./delayed_release.sh $id > l1665/release_$id.log 2>&1 &
done
nohup ./filler.sh >/dev/null 2>&1 &
