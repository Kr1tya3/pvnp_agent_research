#!/bin/bash
# prcheck.sh ID [MINE] : count other authors' open or merged PRs whose title is the step id, from the plain pulls list
# (no search-index delay). With MINE (our PR number), print "LOWER <n>" if another author's PR for the step has a lower number.
id=$1; mine=$2; num=${id#L-meta-}
for pg in 1 2 3; do gh api "repos/open-goat/pequalnp-proofs/pulls?state=all&sort=created&direction=desc&per_page=100&page=$pg" \
  --jq ".[] | select(.user.login != \"Kr1tya3\") | select(.title | test(\"(^|[^0-9])${num}([^0-9]|$)\")) | select(.state == \"open\" or .merged_at != null) | .number" 2>/dev/null; done > /tmp/claude-1000/prc_$id.txt
if [ -n "$mine" ]; then n=$(sort -n /tmp/claude-1000/prc_$id.txt | head -1); [ -n "$n" ] && [ "$n" -lt "$mine" ] && echo "LOWER $n"; else wc -l < /tmp/claude-1000/prc_$id.txt; fi
