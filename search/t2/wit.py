import sys, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
name, s = sys.argv[1], int(sys.argv[2])
if name == 'cmp':   # L-meta-9929: y < x, x = bits 0..2, y = bits 3..5
    n = 6; f = lambda r: int(((r >> 3) & 7) < (r & 7))
elif name == 't27':  # L-meta-10392: at least 2 of 7
    n = 7; f = lambda r: int(bin(r).count('1') >= 2)
pool = IDPool(); cl = []
sel = lambda g, k, w: pool.id(('s', g, k, w)); op = lambda g, o: pool.id(('o', g, o)); val = lambda w, r: pool.id(('v', w, r))
ops = ['and', 'or', 'not']
for g in range(s):
    cl += CardEnc.equals([op(g, o) for o in ops], 1, vpool=pool, encoding=EncType.pairwise).clauses
    for k in (0, 1): cl += CardEnc.equals([sel(g, k, w) for w in range(n + g)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    for w0 in range(n + g):
        for w1 in range(w0): cl.append([-sel(g, 0, w0), -sel(g, 1, w1), op(g, 'not')])
for r in range(1 << n):
    for w in range(n): cl.append([val(w, r)] if (r >> w) & 1 else [-val(w, r)])
    for g in range(s):
        v = val(n + g, r); a = pool.id(('a', g, r)); b = pool.id(('b', g, r))
        for k, x in ((0, a), (1, b)):
            for w in range(n + g): cl += [[-sel(g, k, w), -val(w, r), x], [-sel(g, k, w), val(w, r), -x]]
        A, O, N = op(g, 'and'), op(g, 'or'), op(g, 'not')
        cl += [[-A, -v, a], [-A, -v, b], [-A, v, -a, -b], [-O, v, -a], [-O, v, -b], [-O, -v, a, b], [-N, v, a], [-N, -v, -a]]
    cl.append([val(n + s - 1, r)] if f(r) else [-val(n + s - 1, r)])
t0 = time.time()
with Solver(name='cadical195', bootstrap_with=cl) as S:
    ok = S.solve(); print(name, s, 'SAT' if ok else 'UNSAT', f'{time.time()-t0:.1f}s', flush=True)
    if ok:
        m = set(x for x in S.get_model() if x > 0); C = []
        for g in range(s):
            o = next(o for o in ops if op(g, o) in m); ins = [w for k in (0, 1) for w in range(n + g) if sel(g, k, w) in m]
            C.append((o, ins[:1] if o == 'not' else ins))
        # verify
        ok2 = True
        for r in range(1 << n):
            w = [(r >> i) & 1 for i in range(n)]
            for o, ins in C: w.append(w[ins[0]] & w[ins[1]] if o == 'and' else w[ins[0]] | w[ins[1]] if o == 'or' else 1 - w[ins[0]])
            if w[-1] != f(r): ok2 = False
        print('verified', ok2); print(C)
