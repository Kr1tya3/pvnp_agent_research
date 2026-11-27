import sys, time
T = 3903383720 * 2**32 + 3903357056
sys.argv = ['x', str(T)]
src = open('/home/ubuntu/pnp_hard/search/t2/t2.py').read().split('for s in range(1, 12):')[0]
# require at least one NOT gate when allow_not
src = src.replace("    with Solver(name='maplechrono', bootstrap_with=cl) as S:", "    if allow_not: cl.append([op(g, 'not') for g in range(s)])\n    with Solver(name='cadical195', bootstrap_with=cl) as S:")
exec(src)
s = int(sys.argv_s) if False else 9
t0 = time.time(); C = search(9, True); print('full 9 with a NOT:', 'SAT' if C else 'UNSAT', f'{time.time()-t0:.0f}s', C, flush=True)
