import sys, time
sys.argv = ['x', str(3937069192 * 2**32 + 3901267968)]
src = open('/home/ubuntu/pnp_hard/search/t2/t2.py').read().split('for s in range(1, 12):')[0]
src = src.replace("    with Solver(name='cadical195', bootstrap_with=cl) as S:", "    if allow_not: cl.append([op(g, 'not') for g in range(s)])\n    with Solver(name='cadical195', bootstrap_with=cl) as S:")
assert "cl.append([op(g, 'not') for g in range(s)])" in src
exec(src)
t0 = time.time(); C = search(9, True); print('full 9 with a NOT (cadical195):', 'SAT' if C else 'UNSAT', f'{time.time()-t0:.0f}s', C, flush=True)
