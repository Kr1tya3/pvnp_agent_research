#!/usr/bin/env bash
# release_at.sh <HHMM> <step> <reason>: release at the given UTC time, then stop that step's beat.sh by PID.
until [ "$(date -u +%H%M)" -ge "$1" ]; do sleep 15; done
cd /home/ubuntu/pnp_hard/pequalnp-proofs && tools/pnp.sh release "$2" "$3"; echo
for p in $(pgrep -f "search/beat.sh $2\$"); do kill "$p"; done
f="lean/PEqualNP/Outside/L_$(echo ${2#L-} | tr - _).lean"; git ls-files --error-unmatch "$f" >/dev/null 2>&1 || rm -f "$f"   # only an untracked skeleton
echo "- $2 released $3 at $(date -u +%H:%M) UTC (scheduled)." >> /home/ubuntu/pnp_hard/LOG.md
