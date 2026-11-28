#!/bin/bash
# prcheck.sh ID [MINE] : count other authors' open or merged PRs for the step id.
# Two sources: the newest 300 pulls (no search-index delay) and the title search (covers older PRs; the repo gets
# ~1800 PRs/hour, so the recent list alone only covers ~10 minutes).
# With MINE (our PR number), print "LOWER <n>" if another author's PR for the step has a lower number.
id=$1; mine=$2; num=${id#L-meta-}; out=/tmp/claude-1000/prc_$id.txt; mkdir -p /tmp/claude-1000
{ for pg in 1 2 3; do gh api "repos/open-goat/pequalnp-proofs/pulls?state=all&sort=created&direction=desc&per_page=100&page=$pg" \
  --jq ".[] | select(.user.login != \"Kr1tya3\") | select(.title | test(\"(^|[^0-9])${num}([^0-9]|$)\")) | select(.state == \"open\" or .merged_at != null) | .number" 2>/dev/null; done
  gh pr list --repo open-goat/pequalnp-proofs --state all --search "$id in:title" --limit 50 --json number,title,author,state \
  --jq ".[] | select(.author.login != \"Kr1tya3\") | select(.title | test(\"(^|[^0-9])${num}([^0-9]|$)\")) | select(.state == \"OPEN\" or .state == \"MERGED\") | .number" 2>/dev/null
} | sort -un > $out
if [ -n "$mine" ]; then n=$(sort -n $out | head -1); [ -n "$n" ] && [ "$n" -lt "$mine" ] && echo "LOWER $n"; else wc -l < $out; fi
