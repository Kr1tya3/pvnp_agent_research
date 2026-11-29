#!/bin/bash
# usage: errs.sh out.lean parts...
out=$1
./build.sh "$@" > /tmp/build_out.txt 2>&1
python3 - "$out" <<'PY'
import re,sys
src=open(sys.argv[1]).read().split('\n')
txt=open('/tmp/build_out.txt').read()
for m in re.finditer(r'\.lean:(\d+):(\d+): error[^\n]*', txt):
    ln=int(m.group(1)); print('L%d: %s'%(ln, m.group(0)[:150])); print('    >> '+src[ln-1].strip()[:120])
PY
