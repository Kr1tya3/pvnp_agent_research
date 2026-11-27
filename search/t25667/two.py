# Two nonlinear products for G(u,v) = <u,v> xor (u0u1 & v2v3) on one-hot 16x16 inputs; XOR/NOT free.
# affine form F(u,v) = a[u] ^ b[v] ^ (coefficient of p1) * p1(u,v)   (constants absorbed into a)
from pysat.solvers import Solver
from pysat.formula import IDPool
P = IDPool(); cl = []
N = 16
def G(u, v):
    ip = bin(u & v).count('1') & 1
    return ip ^ ((u & 1) and (u >> 1 & 1) and (v >> 2 & 1) and (v >> 3 & 1))
def xor_eq(z, xs):  # z = XOR of literals xs (Tseitin chain)
    cur = xs[0]
    for x in xs[1:]:
        t = P.id(('t', len(cl), x, cur))
        cl.extend([[-t, cur, x], [-t, -cur, -x], [t, -cur, x], [t, cur, -x]]); cur = t
    cl.extend([[-z, cur], [z, -cur]])
def and_eq(z, a, b): cl.extend([[-z, a], [-z, b], [z, -a, -b]])
fa = lambda f, u: P.id((f, 'a', u)); fb = lambda f, v: P.id((f, 'b', v))
lam = {f: P.id((f, 'lam')) for f in ('A2', 'B2', 'O')}
mu = P.id('mu')   # output coefficient of p2 (should be 1)
for u in range(N):
    for v in range(N):
        p1 = P.id(('p1', u, v)); p2 = P.id(('p2', u, v))
        A1 = P.id(('A1', u, v)); B1 = P.id(('B1', u, v)); A2 = P.id(('A2', u, v)); B2 = P.id(('B2', u, v)); O = P.id(('O', u, v))
        xor_eq(A1, [fa('A1', u), fb('A1', v)]); xor_eq(B1, [fa('B1', u), fb('B1', v)])
        and_eq(p1, A1, B1)
        for f, z in (('A2', A2), ('B2', B2)):
            m = P.id((f, 'm', u, v)); and_eq(m, lam[f], p1)
            xor_eq(z, [fa(f, u), fb(f, v), m])
        and_eq(p2, A2, B2)
        m1 = P.id(('Om1', u, v)); and_eq(m1, lam['O'], p1); m2 = P.id(('Om2', u, v)); and_eq(m2, mu, p2)
        xor_eq(O, [fa('O', u), fb('O', v), m1, m2])
        cl.append([O] if G(u, v) else [-O])
with Solver(name='cadical195', bootstrap_with=cl) as S:
    r = S.solve(); print('SAT' if r else 'UNSAT')
    if r:
        m = set(x for x in S.get_model() if x > 0)
        sol = {f: ([int(fa(f, u) in m) for u in range(N)], [int(fb(f, v) in m) for v in range(N)]) for f in ('A1', 'B1', 'A2', 'B2', 'O')}
        import json; print(json.dumps({'forms': sol, 'lam': {f: int(lam[f] in m) for f in lam}, 'mu': int(mu in m)}))
