#!/bin/bash
# park_submit.sh ID FILE : under the short submit.lock (also taken by the filler's draws), park every other untracked
# Outside/*.lean, then tools/pnp.sh submit ID. The caller restores the parked files afterwards. Run from the proofs clone.
id=$1; f=$2; park=/home/ubuntu/pnp_hard/search/find/parked; mkdir -p $park
exec 8>/home/ubuntu/pnp_hard/search/find/submit.lock; flock 8
for g in $(git status --porcelain | awk '$1=="??" {print $2}' | grep '^lean/PEqualNP/Outside/' | grep -v "^$f\$"); do mv "$g" $park/; done
unset PNP_X PNP_LINKEDIN
PATH=/home/ubuntu/pnp_hard/search/red/ghwrap:$PATH tools/pnp.sh submit $id 2>&1
