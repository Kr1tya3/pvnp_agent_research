import sys
sys.argv = ['x', str(3937069192 * 2**32 + 3901267968)]
exec(open('/home/ubuntu/pnp_hard/search/t2/t2.py').read().split('for s in range(1, 12):')[0])
import json
for s in (7, 8):
    C = search(s, False); print('mono', s, 'SAT' if C else 'UNSAT', C, flush=True)
    if C: json.dump(C, open('w16090_mono.json', 'w')); break
