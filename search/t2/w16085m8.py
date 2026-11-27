import sys
sys.argv = ['x', str(3903383720 * 2**32 + 3903357056)]
exec(open('/home/ubuntu/pnp_hard/search/t2/t2.py').read().split('for s in range(1, 12):')[0])
for s in [8]:
    C = search(s, False)
    print('mono', s, 'SAT' if C else 'UNSAT', C, flush=True)
    if C: break
