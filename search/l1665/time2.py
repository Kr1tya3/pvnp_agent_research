import sys, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from fullbasis2 import build
from pysat.solvers import Solver
E = [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(5,7),(6,8),(8,5)]
n = 9
second = sys.argv[1]   # 'AND:4:9' | 'OR:4:9' | 'AND:6:7'
for s in map(int, sys.argv[2:]):
    cnf, pool, ni = build(n, E, s, None, sb=False)
    op, a, b = second.split(':'); a, b = int(a), int(b)
    units = [[pool.id(('not', 0))], [pool.id(('s', 0, 0, 0))], [pool.id(('s', 0, 1, 0))],
             [pool.id(('and', 1) if op == 'AND' else ('or', 1))], [pool.id(('s', 1, 0, a))], [pool.id(('s', 1, 1, b))]]
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses + units) as S:
        r = S.solve()
    print(f's={s} {second}: {"SAT" if r else "UNSAT"} {time.time()-t0:.1f}s vars={cnf.nv} clauses={len(cnf.clauses)}', flush=True)
