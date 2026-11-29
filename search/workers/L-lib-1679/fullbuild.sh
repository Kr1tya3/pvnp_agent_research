#!/bin/bash
cd /home/ubuntu/pnp_hard/search/workers/L-lib-1679
{ printf 'import Mathlib\nimport PEqualNP.Defs\n\nnamespace PEqualNP.Outside.L_lib_1679\nopen Classical\n'; for f in b1 b2 b3 b4 b5 b6 b7 b8 b9 b10; do cat $f.lean; done; printf '\nend PEqualNP.Outside.L_lib_1679\n'; cat glue.lean; } > L_lib_1679.lean
source ~/.elan/env; cd /home/ubuntu/pnp_hard/pequalnp-proofs/lean && lake env lean /home/ubuntu/pnp_hard/search/workers/L-lib-1679/L_lib_1679.lean > /tmp/build_out.txt 2>&1
python3 - <<'PY'
import re
src=open('/home/ubuntu/pnp_hard/search/workers/L-lib-1679/L_lib_1679.lean').read().split('\n')
txt=open('/tmp/build_out.txt').read()
for m in re.finditer(r'\.lean:(\d+):(\d+): error[^\n]*', txt):
    ln=int(m.group(1)); print('L%d: %s'%(ln, m.group(0)[:150])); print('    >> '+src[ln-1].strip()[:120])
PY
