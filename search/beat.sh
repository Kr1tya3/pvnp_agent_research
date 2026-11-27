#!/usr/bin/env bash
# beat.sh <step-id>: renew the lease every 10 min; retry transient errors every 60 s; stop only on HTTP 410.
id="$1"; cd /home/ubuntu/pnp_hard/pequalnp-proofs || exit 1
lease=$(python3 -c "import json,sys;print(json.load(open('.pnp/'+sys.argv[1]+'.json'))['lease']['id'])" "$id")
while true; do
  code=$(curl -s -o /home/ubuntu/pnp_hard/search/beatlogs/beat-$id.json -w '%{http_code}' -X POST "https://pequalnp.com/desk/beat?lease=$lease")
  echo "$(date -u +%H:%M:%S) $id HTTP $code"
  [ "$code" = "410" ] && { echo "$id: lease gone (410), stopping"; exit 0; }
  if [ "$code" = "200" ]; then sleep 290; else sleep 60; fi
done
