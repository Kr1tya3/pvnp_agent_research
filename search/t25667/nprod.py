# nprod.py K P : can P nonlinear gates compute G(u,v) = <u,v>_K xor (u0u1 & v2v3) on one-hot 2^K x 2^K inputs?
# model: p_i = A_i * B_i, A_i,B_i = a(u) ^ b(v) ^ sum_{j<i} lam p_j ; output = a(u) ^ b(v) ^ sum mu_j p_j  (XOR/NOT free)
import sys
from pysat.solvers import Solver
from pysat.formula import IDPool
K, NP = int(sys.argv[1]), int(sys.argv[2]); N = 1 << K
P = IDPool(); cl = []
def G(u, v): return (bin(u & v).count('1') & 1) ^ ((u & 1) and (u >> 1 & 1) and (v >> 2 & 1) and (v >> 3 & 1))
cnt = [0]
def xor_eq(z, xs):
    cur = xs[0]
    for x in xs[1:]:
        cnt[0] += 1; t = P.id(('t', cnt[0]))
        cl.extend([[-t, cur, x], [-t, -cur, -x], [t, -cur, x], [t, cur, -x]]); cur = t
    cl.extend([[-z, cur], [z, -cur]])
def and_eq(z, a, b): cl.extend([[-z, a], [-z, b], [z, -a, -b]])
fa = lambda f, u: P.id((f, 'a', u)); fb = lambda f, v: P.id((f, 'b', v)); lam = lambda f, j: P.id((f, 'lam', j))
forms = [(f'A{i}', i) for i in range(NP)] + [(f'B{i}', i) for i in range(NP)] + [('O', NP)]
for u in range(N):
    for v in range(N):
        p = [P.id(('p', i, u, v)) for i in range(NP)]
        val = {}
        for f, lim in forms:
            z = P.id((f, 'val', u, v)); terms = [fa(f, u), fb(f, v)]
            for j in range(lim):
                m = P.id((f, 'm', j, u, v)); and_eq(m, lam(f, j), p[j]); terms.append(m)
            xor_eq(z, terms); val[f] = z
        for i in range(NP): and_eq(p[i], val[f'A{i}'], val[f'B{i}'])
        cl.append([val['O']] if G(u, v) else [-val['O']])
with Solver(name='cadical195', bootstrap_with=cl) as S:
    print(K, NP, 'SAT' if S.solve() else 'UNSAT', flush=True)
