#!/usr/bin/env python3
"""u2sat.py T s [pts_true,pts_false as json]: is there a circuit of s AND-type gates ((a^p)&(b^q))^r computing table T (6 inputs) on all points (or on given pairs)?"""
import sys, time, json, itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
def u2(T, s, points=None, n=6, solver='cadical195'):
    if points is None: points = list(range(1 << n))
    pool = IDPool(); cl = []
    sel = lambda g, k, w: pool.id(('s', g, k, w)); val = lambda w, r: pool.id(('v', w, r))
    P = lambda g, j: pool.id(('p', g, j))
    for g in range(s):
        for k in (0, 1): cl += CardEnc.equals([sel(g, k, w) for w in range(n + g)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
        for w0 in range(n + g):
            for w1 in range(w0 + 1): cl.append([-sel(g, 0, w0), -sel(g, 1, w1)])
    for h in range(s - 1): cl.append([sel(g, k, n + h) for g in range(h + 1, s) for k in (0, 1)])
    for r in points:
        t = (T >> r) & 1
        for w in range(n): cl.append([val(w, r)] if (r >> w) & 1 else [-val(w, r)])
        for g in range(s):
            v = val(n + g, r); a = pool.id(('a', g, r)); b = pool.id(('b', g, r)); m = pool.id(('m', g, r))
            for k, x in ((0, a), (1, b)):
                for w in range(n + g): cl += [[-sel(g, k, w), -val(w, r), x], [-sel(g, k, w), val(w, r), -x]]
            # a' = a xor p0, b' = b xor p1, m = a' & b', v = m xor p2
            ap = pool.id(('ap', g, r)); bp = pool.id(('bp', g, r))
            for (x, y, p) in ((a, ap, P(g, 0)), (b, bp, P(g, 1)), (m, v, P(g, 2))):
                cl += [[-x, -p, -y], [x, p, -y], [x, -p, y], [-x, p, y]]
            cl += [[-m, ap], [-m, bp], [m, -ap, -bp]]
        cl.append([val(n + s - 1, r)] if t else [-val(n + s - 1, r)])
    with Solver(name=solver, bootstrap_with=cl) as S:
        return S.solve()
if __name__ == '__main__':
    T, s = int(sys.argv[1]), int(sys.argv[2]); t0 = time.time()
    print(T, s, 'SAT' if u2(T, s) else 'UNSAT', f'{time.time()-t0:.1f}s', flush=True)
