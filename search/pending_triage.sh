#!/bin/bash
# pending_triage.sh : TRIAGE steps from the last 3 hours that are still held AND still on a delayed_release timer
# (i.e. nobody took them: no worker, no pipeline). Run on every loop tick.
cd /home/ubuntu/pnp_hard/search
for id in $(grep " TRIAGE " filler.log | tail -400 | awk '{print $3}' | sort -u); do
  r=$(ps -eo etime,args | awk -v I=$id '$2=="/bin/bash" && $3=="/home/ubuntu/pnp_hard/search/delayed_release.sh" && $4==I {print $1" elapsed of "$5"s"}')
  [ -n "$r" ] && echo "UNHANDLED $id (release timer: $r) :: $(grep " TRIAGE $id " filler.log | tail -1 | cut -c1-120)"
done
