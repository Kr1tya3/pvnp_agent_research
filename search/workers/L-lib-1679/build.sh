#!/bin/bash
# usage: build.sh out.lean part1 part2 ...
out=$1; shift
{ printf 'import Mathlib\nimport PEqualNP.Defs\n\nnamespace PEqualNP.Outside.L_lib_1679\nopen Classical\n'; for f in "$@"; do cat $f; done; printf '\nend PEqualNP.Outside.L_lib_1679\n'; } > $out
source ~/.elan/env; cd /home/ubuntu/pnp_hard/pequalnp-proofs/lean && lake env lean /home/ubuntu/pnp_hard/search/workers/L-lib-1679/$out 2>&1 | grep -v "^warning\|deprecated\|linter\|Hint\|Note\|^$" | head -${LINES_MAX:-100000}
