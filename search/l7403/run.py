import sys, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from fullbasis2 import build, decode
from pysat.solvers import Solver
E = [(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,6),(5,7),(6,7)]
n = 8; s = int(sys.argv[1]); solver = sys.argv[2]
cnf, pool, ni = build(n, E, s, None, sb=True)
t0 = time.time()
with Solver(name=solver, bootstrap_with=cnf.clauses) as S:
    r = S.solve()
    print(f's={s} {solver}: {"SAT" if r else "UNSAT"} {time.time()-t0:.1f}s vars={cnf.nv} clauses={len(cnf.clauses)}', flush=True)
    if r: print(decode(S.get_model(), pool, s, ni), flush=True)
