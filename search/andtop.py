import sys, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from junktie import graphs, mis_list, encode, decode
from pysat.solvers import Solver
maxn = int(sys.argv[1])
for n, E in graphs(maxn):
    if len(E) < 3: continue
    M = mis_list(n, E); tau = n - max(bin(I).count('1') for I in M); s = len(E) + tau - 1
    cl, pool = encode(n, E, s, M, want_junk=False)
    cl.append([pool.id(('A', s - 1))])
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=cl) as S:
        ok = S.solve(); C = decode(S.get_model(), pool, n, s) if ok else None
    print(f'n={n} E={E} s={s} tree={len(E)==n-1}: {"AND-TOP" if ok else "none"} ({time.time()-t0:.1f}s) {C if ok else ""}', flush=True)
