import sys, time, itertools
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from fullbasis2 import build, decode
from pysat.solvers import Solver
def sim(c, n, r):
    w = [bool((r>>i)&1) for i in range(n)]
    for _, op, ins in c:
        x = [w[i] for i in ins]; w.append(all(x) if op=='AND' else any(x) if op=='OR' else not x[0])
    return w[-1]
def tau(n, E):
    for k in range(n+1):
        for S in itertools.combinations(range(n), k):
            if all(u in S or v in S for u,v in E): return k
def c4free(n, E):
    A = {(u,v) for u,v in E} | {(v,u) for u,v in E}
    return not any((a,b) in A and (b,c) in A and (c,d) in A and (d,a) in A
                   for a,b,c,d in itertools.permutations(range(n),4))
G = {
 'K3':      (3, '01,12,20'),
 'paw':     (4, '01,12,20,03'),
 'bull':    (5, '01,12,20,03,14'),
 'K3+P2':   (5, '01,12,20,23,34'),
 'bowtie':  (5, '01,12,20,03,34,40'),
 'net':     (6, '01,12,20,03,14,25'),
 'K3-K3':   (6, '01,12,20,23,34,45,53'),
 'F3':      (7, '01,02,12,03,04,34,05,06,56'),
}
for name,(n,es) in G.items():
    E = [(int(e[0]),int(e[1])) for e in es.split(',')]
    assert c4free(n,E)
    t = tau(n,E); tgt = len(E)+t-1
    f = lambda r: any((r>>u)&1 and (r>>v)&1 for u,v in E)
    out = []
    for s in (tgt-1, tgt):
        cnf,pool,ni = build(n,E,s)
        cl = cnf.clauses + [[-pool.id(('not',g))] for g in range(s)]   # monotone: no NOT gates
        t0=time.time()
        with Solver(name='cadical195', bootstrap_with=cl) as S:
            ok=S.solve(); dt=time.time()-t0; v=''
            if ok:
                c=decode(S.get_model(),pool,s,ni); v=' verified' if all(sim(c,n,r)==f(r) for r in range(1<<n)) else ' WRONG'
        out.append(f's={s}:{"SAT" if ok else "UNSAT"}({dt:.1f}s{v})')
    print(f'{name}: E={len(E)} tau={t} E+tau-1={tgt} | ' + '  '.join(out), flush=True)
