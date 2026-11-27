import sys, time, random
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
name, s = sys.argv[1], int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
random.seed(seed)
if name == 'mux':   # L-meta-9934/9939: x0..x2 select, data x3..x10, out = x[3 + idx]
    n = 11; f = lambda r: (r >> (3 + (r & 7))) & 1
pool = IDPool(); S = Solver(name='cadical195')
sel = lambda g, k, w: pool.id(('s', g, k, w)); op = lambda g, o: pool.id(('o', g, o)); val = lambda w, r: pool.id(('v', w, r))
ops = ['and', 'or', 'not']
for g in range(s):
    for c in CardEnc.equals([op(g, o) for o in ops], 1, vpool=pool, encoding=EncType.pairwise).clauses: S.add_clause(c)
    for k in (0, 1):
        for c in CardEnc.equals([sel(g, k, w) for w in range(n + g)], 1, vpool=pool, encoding=EncType.seqcounter).clauses: S.add_clause(c)
    for w0 in range(n + g):
        for w1 in range(w0): S.add_clause([-sel(g, 0, w0), -sel(g, 1, w1), op(g, 'not')])
for g in range(s - 1):   # every non-output gate read
    S.add_clause([sel(h, k, n + g) for h in range(g + 1, s) for k in (0, 1)])
def addrow(r):
    for w in range(n): S.add_clause([val(w, r)] if (r >> w) & 1 else [-val(w, r)])
    for g in range(s):
        v = val(n + g, r); a = pool.id(('a', g, r)); b = pool.id(('b', g, r))
        for k, x in ((0, a), (1, b)):
            for w in range(n + g): S.add_clause([-sel(g, k, w), -val(w, r), x]); S.add_clause([-sel(g, k, w), val(w, r), -x])
        A, O, N = op(g, 'and'), op(g, 'or'), op(g, 'not')
        for c in [[-A, -v, a], [-A, -v, b], [-A, v, -a, -b], [-O, v, -a], [-O, v, -b], [-O, -v, a, b], [-N, v, a], [-N, -v, -a]]: S.add_clause(c)
    S.add_clause([val(n + s - 1, r)] if f(r) else [-val(n + s - 1, r)])
rows = random.sample(range(1 << n), 24)
for r in rows: addrow(r)
t0 = time.time(); it = 0
while True:
    it += 1
    if not S.solve(): print(name, s, 'UNSAT on', len(rows), 'rows', f'{time.time()-t0:.0f}s', flush=True); break
    m = set(x for x in S.get_model() if x > 0); C = []
    for g in range(s):
        o = next(o for o in ops if op(g, o) in m); ins = [w for k in (0, 1) for w in range(n + g) if sel(g, k, w) in m]
        C.append((o, ins[:1] if o == 'not' else ins))
    bad = []
    for r in range(1 << n):
        w = [(r >> i) & 1 for i in range(n)]
        for o, ins in C: w.append(w[ins[0]] & w[ins[1]] if o == 'and' else w[ins[0]] | w[ins[1]] if o == 'or' else 1 - w[ins[0]])
        if w[-1] != f(r): bad.append(r)
    if not bad:
        print(name, s, 'FOUND', f'{time.time()-t0:.0f}s iters', it, flush=True); print(C); import json; json.dump(C, open(f'wit_{name}_{s}.json', 'w')); break
    for r in random.sample(bad, min(4, len(bad))): rows.append(r); addrow(r)
    if it % 10 == 0: print('iter', it, 'rows', len(rows), f'{time.time()-t0:.0f}s', flush=True)
