import sys, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from fullbasis2 import build
from pysat.solvers import Solver
E = [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
n = 11; R = 1 << n
f = lambda r: any((r>>u)&1 and (r>>v)&1 for u,v in E)
T = [r for r in range(R) if f(r)]; F = [r for r in range(R) if not f(r)]
mint = [r for r in T if not any(q != r and q & r == q for q in T)]
maxf = [r for r in F if not any(q != r and q & r == r for q in F)]
rows = sorted(set(mint + maxf)); print('rows', len(rows), 'minT', len(mint), 'maxF', len(maxf), flush=True)
for s in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    cnf, pool, ni = build(n, E, s, None, True, rows=rows)
    cl = cnf.clauses + [[-pool.id(('not', g))] for g in range(s)]
    t = time.time()
    with Solver(name='cadical195', bootstrap_with=cl) as S:
        ok = S.solve()
    print(f's={s}: {"SAT" if ok else "UNSAT"} {time.time()-t:.1f}s vars={cnf.nv} clauses={len(cl)}', flush=True)
