#!/bin/bash
# delayed_release.sh ID [SECONDS=300] : wait, release missing_lemma, stop its beat loop, remove the skeleton
id=$1; sleep ${2:-300}; reason=${3:-missing_lemma}
cd /home/ubuntu/pnp_hard/pequalnp-proofs && tools/pnp.sh release $id $reason
for p in $(pgrep -f "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$"); do kill $p; done
rm -f lean/PEqualNP/Outside/${id//-/_}.lean
