import sys, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
import os
mod = os.environ.get("ENC","fullbasis")
build = __import__(mod).build; decode = __import__(mod).decode
from pysat.solvers import Solver
def sim(circ, n, extra, r):
    w = [bool((r>>i)&1) for i in range(n)]
    if extra:
        op,a,b = extra; w.append((w[a] and w[b]) if op=='AND' else (w[a] or w[b]))
    for _, op, ins in circ:
        x = [w[i] for i in ins]
        w.append(all(x) if op=='AND' else any(x) if op=='OR' else not x[0])
    return w[-1]
def run(name, n, edges, sizes, extra=None):
    f = lambda r: any((r>>u)&1 and (r>>v)&1 for u,v in edges)
    for s in sizes:
        cnf,pool,ni = build(n, edges, s, extra); t=time.time()
        with Solver(name='cadical195', bootstrap_with=cnf.clauses) as S:
            ok = S.solve(); dt=time.time()-t
            msg=''
            if ok:
                c = decode(S.get_model(), pool, s, ni)
                good = all(sim(c,n,extra,r)==f(r) for r in range(1<<n)); msg = 'verified' if good else 'WRONG'
        print(f'{name} s={s}: {"SAT" if ok else "UNSAT"} {dt:.2f}s {msg}', flush=True)
E = lambda s: [(int(e[0]),int(e[1])) for e in s.split(',')]
run('P3', 3, E('01,12'), [1,2])
run('P4', 4, E('01,12,23'), [2,3,4])
run('C4', 4, E('01,12,23,30'), [2,3])
run('C5', 5, E('01,12,23,34,40'), [4,5,6,7])
run('C6', 6, E('01,12,23,34,45,50'), [5,6,7,8])
