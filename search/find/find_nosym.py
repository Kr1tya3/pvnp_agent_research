#!/usr/bin/env python3
"""find.py SPEC S [solver] : look for a fan-in-two circuit of exactly S gates (output = last gate) right on SPEC's rows.
SPEC names an entry in specs.py giving n, rows [(input bits as int, target)], ops, notgate flag
(notgate: no NOT reads a NOT, some NOT reads a gate, every gate read later or the output)."""
import sys, time, json
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/find')
import specs
name, s = sys.argv[1], int(sys.argv[2]); solver = sys.argv[3] if len(sys.argv) > 3 else 'cadical195'
n, rows, ops, notgate = specs.get(name)
pool = IDPool(); cl = []
sel = lambda g, k, w: pool.id(('s', g, k, w)); op = lambda g, o: pool.id(('o', g, o)); val = lambda w, r: pool.id(('v', w, r))
for g in range(s):
    cl += CardEnc.equals([op(g, o) for o in ops], 1, vpool=pool, encoding=EncType.pairwise).clauses
    for k in (0, 1): cl += CardEnc.equals([sel(g, k, w) for w in range(n + g)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    for w0 in range(n + g):
        for w1 in range(w0 + 1):   # binary gates read two distinct wires, first the later one; NOT reads wire 0 (unused) as second
            if 'not' in ops: cl.append([-sel(g, 0, w0), -sel(g, 1, w1), op(g, 'not')] if w1 < w0 else [-sel(g, 0, w0), -sel(g, 1, w1), op(g, 'not')])
            else: cl.append([-sel(g, 0, w0), -sel(g, 1, w1)])
    if 'not' in ops:
        for w in range(1, n + g): cl.append([-op(g, 'not'), -sel(g, 1, w)])   # a NOT's second selector is wire 0
if notgate == 'any':   # some NOT gate (on anything); NOT of NOT allowed
    cl.append([op(g, 'not') for g in range(s)])
elif notgate:
    for g in range(s):
        for h in range(g):   # no NOT reads a NOT
            cl.append([-op(g, 'not'), -sel(g, 0, n + h), -op(h, 'not')])
    # some NOT reads a gate
    z = [pool.id(('ng', g, h)) for g in range(s) for h in range(g)]
    for g in range(s):
        for h in range(g):
            x = pool.id(('ng', g, h)); cl += [[-x, op(g, 'not')], [-x, sel(g, 0, n + h)]]
    cl.append(z)
    # every gate but the last is read by a later gate
    for h in range(s - 1):
        cl.append([sel(g, k, n + h) for g in range(h + 1, s) for k in (0, 1)])
for r, t in rows:
    for w in range(n): cl.append([val(w, r)] if (r >> w) & 1 else [-val(w, r)])
    for g in range(s):
        v = val(n + g, r); a = pool.id(('a', g, r)); b = pool.id(('b', g, r))
        for k, x in ((0, a), (1, b)):
            for w in range(n + g): cl += [[-sel(g, k, w), -val(w, r), x], [-sel(g, k, w), val(w, r), -x]]
        A, O = op(g, 'and'), op(g, 'or')
        cl += [[-A, -v, a], [-A, -v, b], [-A, v, -a, -b], [-O, v, -a], [-O, v, -b], [-O, -v, a, b]]
        if 'not' in ops: N = op(g, 'not'); cl += [[-N, v, a], [-N, -v, -a]]
    cl.append([val(n + s - 1, r)] if t else [-val(n + s - 1, r)])
t0 = time.time()
with Solver(name=solver, bootstrap_with=cl) as S:
    ok = S.solve(); print(name, s, 'SAT' if ok else 'UNSAT', f'{time.time()-t0:.1f}s', flush=True)
    if ok:
        m = set(x for x in S.get_model() if x > 0); C = []
        for g in range(s):
            o = next(o for o in ops if op(g, o) in m)
            ins = [w for k in (0, 1) for w in range(n + g) if sel(g, k, w) in m]
            C.append((o, ins[:1] if o == 'not' else ins))
        # verify
        for r, t in rows:
            W = [(r >> i) & 1 for i in range(n)]
            for o, ins in C:
                W.append(W[ins[0]] & W[ins[1]] if o == 'and' else W[ins[0]] | W[ins[1]] if o == 'or' else 1 - W[ins[0]])
            assert W[-1] == t, (r, t)
        print('verified', json.dumps(C), flush=True)
