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
import os as _os_mm
n, rows, ops, notgate = specs.get(name)
if _os_mm.environ.get('FIND_MINMAX'):   # monotone target: minimal true and maximal false points suffice
    _f = dict(rows)
    rows = [(r, t) for r, t in rows if (t and all(not _f[r & ~(1 << i)] for i in range(n) if r >> i & 1)) or (not t and all(_f[r | (1 << i)] for i in range(n) if not r >> i & 1))]
import os as _os0
if _os0.environ.get('FIND_DEGEN') and 'not' in ops: ops = ops + ['id', 'one', 'zero']   # AND of one wire, AND [] = true, OR [] = false
UN = [o for o in ops if o in ('not', 'id', 'one', 'zero')]
pool = IDPool(); cl = []
sel = lambda g, k, w: pool.id(('s', g, k, w)); op = lambda g, o: pool.id(('o', g, o)); val = lambda w, r: pool.id(('v', w, r))
for g in range(s):
    cl += CardEnc.equals([op(g, o) for o in ops], 1, vpool=pool, encoding=EncType.pairwise).clauses
    for k in (0, 1): cl += CardEnc.equals([sel(g, k, w) for w in range(n + g)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    for w0 in range(n + g):
        for w1 in range(w0 + 1):   # binary gates read two distinct wires, first the later one; NOT reads wire 0 (unused) as second
            if UN: cl.append([-sel(g, 0, w0), -sel(g, 1, w1)] + [op(g, o) for o in UN])
            else: cl.append([-sel(g, 0, w0), -sel(g, 1, w1)])
    for o in UN:
        for w in range(1, n + g): cl.append([-op(g, o), -sel(g, 1, w)])   # a unary gate's second selector is wire 0
import os as _os
if _os.environ.get('FIND_PREFIX'):   # 'or:0,1;not:2' : force the first gates (binary: sel0 = earlier wire, sel1 = later; NOT: sel1 = wire 0)
    for g, item in enumerate(_os.environ['FIND_PREFIX'].split(';')):
        o, ins = item.split(':'); ins = sorted(int(x) for x in ins.split(','))
        cl.append([op(g, o)])
        if o == 'not': cl += [[sel(g, 0, ins[0])], [sel(g, 1, 0)]]
        else: cl += [[sel(g, 0, ins[0])], [sel(g, 1, ins[1])]]
if _os.environ.get('FIND_MAXNOT') and 'not' in ops:   # at most FIND_MAXNOT NOT gates
    cl += CardEnc.atmost([op(g, 'not') for g in range(s)], int(_os.environ['FIND_MAXNOT']), vpool=pool, encoding=EncType.seqcounter).clauses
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
import os
if os.environ.get('FIND_SYM') and not notgate:
    # no dead gates: every gate but the last is read by a later gate
    for h in range(s - 1):
        cl.append([sel(g, k, n + h) for g in range(h + 1, s) for k in (0, 1)])
    # canonical order: if gate g+1 does not read gate g, (in0, in1) of g+1 is lexicographically >= that of g
    for g in range(s - 1):
        rd = pool.id(('rd', g + 1, g))
        cl += [[-rd, sel(g + 1, 0, n + g), sel(g + 1, 1, n + g)], [rd, -sel(g + 1, 0, n + g)], [rd, -sel(g + 1, 1, n + g)]]
        for a0 in range(n + g):
            for b0 in range(a0):   # in0(g+1) = b0 < a0 = in0(g): forbidden unless g+1 reads g
                cl.append([-sel(g, 0, a0), -sel(g + 1, 0, b0), rd])
            for a1 in range(n + g):
                for b1 in range(a1 + 1):   # same in0, in1(g+1) <= in1(g): only if ops differ is it new; forbid same-op duplicates and decreasing
                    if b1 < a1:
                        cl.append([-sel(g, 0, a0), -sel(g + 1, 0, a0), -sel(g, 1, a1), -sel(g + 1, 1, b1), rd])
for r, t in rows:
    for w in range(n): cl.append([val(w, r)] if (r >> w) & 1 else [-val(w, r)])
    for g in range(s):
        v = val(n + g, r); a = pool.id(('a', g, r)); b = pool.id(('b', g, r))
        for k, x in ((0, a), (1, b)):
            for w in range(n + g): cl += [[-sel(g, k, w), -val(w, r), x], [-sel(g, k, w), val(w, r), -x]]
        A, O = op(g, 'and'), op(g, 'or')
        cl += [[-A, -v, a], [-A, -v, b], [-A, v, -a, -b], [-O, v, -a], [-O, v, -b], [-O, -v, a, b]]
        if 'not' in ops: N = op(g, 'not'); cl += [[-N, v, a], [-N, -v, -a]]
        if 'id' in ops: I = op(g, 'id'); cl += [[-I, -v, a], [-I, v, -a]]; cl += [[-op(g, 'one'), v], [-op(g, 'zero'), -v]]
    if _os0.environ.get('FIND_ANYOUT'):
        for w in range(n, n + s): cl.append([-pool.id(('out', w)), val(w, r)] if t else [-pool.id(('out', w)), -val(w, r)])
    else: cl.append([val(n + s - 1, r)] if t else [-val(n + s - 1, r)])
if _os0.environ.get('FIND_ANYOUT'): cl += CardEnc.equals([pool.id(('out', w)) for w in range(n, n + s)], 1, vpool=pool, encoding=EncType.pairwise).clauses
if _os.environ.get('FIND_EXTRA'): exec(open(_os.environ['FIND_EXTRA']).read())   # extra clauses (sees cl, sel, op, val, pool, s, n, rows)
t0 = time.time()
with Solver(name=solver, bootstrap_with=cl) as S:
    ok = S.solve(); print(name, s, 'SAT' if ok else 'UNSAT', f'{time.time()-t0:.1f}s', flush=True)
    if ok:
        m = set(x for x in S.get_model() if x > 0); C = []
        for g in range(s):
            o = next(o for o in ops if op(g, o) in m)
            ins = [w for k in (0, 1) for w in range(n + g) if sel(g, k, w) in m]
            C.append((o, ins[:1] if o in ('not', 'id') else [] if o in ('one', 'zero') else ins))
        OUT = next((w for w in range(n, n + s) if pool.id(('out', w)) in m), n + s - 1) if _os0.environ.get('FIND_ANYOUT') else n + s - 1
        # verify
        for r, t in rows:
            W = [(r >> i) & 1 for i in range(n)]
            for o, ins in C:
                W.append(W[ins[0]] & W[ins[1]] if o == 'and' else W[ins[0]] | W[ins[1]] if o == 'or' else 1 - W[ins[0]] if o == 'not' else W[ins[0]] if o == 'id' else 1 if o == 'one' else 0)
            assert W[OUT] == t, (r, t)
        print('verified', json.dumps(C), flush=True)
        if OUT != n + s - 1: print('output', OUT, flush=True)
