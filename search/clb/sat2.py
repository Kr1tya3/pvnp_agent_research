#!/usr/bin/env python3
"""sat2.py M s [solver] : monotone fan-in-two circuit of exactly s AND/OR gates (each reading two distinct
earlier wires) on 8 wires (4 left one-hot, 4 right one-hot) with two output wires (any wire, inputs included)
giving graph M (bit 4u+v) and its complement on the 16 one-hot rows.  Prints SAT + json or UNSAT.
Gates of fan-in 0/1 are never needed: a copy can be removed (redirect readers), a constant gate is only useful
as an output (true = complete graph), handled separately by the caller (both graphs non-constant here)."""
import sys, time, json
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def solve(M, s, solver='cadical195', sym=True, single=False, extra=None, enum=0):
    # single: only graph M (output = last gate); call with ~M & 0xffff for the complement
    n = 8
    rows = []
    for u in range(4):
        for v in range(4):
            x = [int(i == u) for i in range(4)] + [int(j == v) for j in range(4)]
            rows.append((x, (M >> (4 * u + v)) & 1))
    pool = IDPool(); cl = []
    sel = lambda g, k, w: pool.id(('s', g, k, w))
    isand = lambda g: pool.id(('and', g))
    val = lambda w, r: pool.id(('v', w, r))
    o1 = lambda w: pool.id(('o1', w)); o2 = lambda w: pool.id(('o2', w))
    for g in range(s):
        # k=0 reads the larger wire index, k=1 a strictly smaller one
        for k in (0, 1):
            cl += CardEnc.equals([sel(g, k, w) for w in range(n + g)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
        for w0 in range(n + g):
            for w1 in range(w0, n + g):
                cl.append([-sel(g, 0, w0), -sel(g, 1, w1)])
    W = n + s
    cl += CardEnc.equals([o1(w) for w in range(W)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    cl += CardEnc.equals([o2(w) for w in range(W)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    if single: cl += [[o1(W - 1)], [o2(W - 1)]]
    for r, (x, t) in enumerate(rows):
        for w in range(n):
            cl.append([val(w, r)] if x[w] else [-val(w, r)])
        for g in range(s):
            v = val(n + g, r); a = pool.id(('a', g, r)); b = pool.id(('b', g, r))
            for k, z in ((0, a), (1, b)):
                for w in range(n + g):
                    cl += [[-sel(g, k, w), -val(w, r), z], [-sel(g, k, w), val(w, r), -z]]
            A = isand(g)
            cl += [[-A, -v, a], [-A, -v, b], [-A, v, -a, -b], [A, v, -a], [A, v, -b], [A, -v, a, b]]
        for w in range(W):
            cl.append([-o1(w), val(w, r)] if t else [-o1(w), -val(w, r)])
            if not single: cl.append([-o2(w), -val(w, r)] if t else [-o2(w), val(w, r)])
    if sym:
        # every gate is read later or is an output
        for h in range(s if sym != 'order' else 0):
            cl.append([sel(g, k, n + h) for g in range(h + 1, s) for k in (0, 1)] + [o1(n + h), o2(n + h)])
        # adjacent independent gates in nondecreasing (in0, in1) order
        for g in range(s - 1):
            rd = pool.id(('rd', g + 1, g))
            cl += [[-rd, sel(g + 1, 0, n + g), sel(g + 1, 1, n + g)], [rd, -sel(g + 1, 0, n + g)], [rd, -sel(g + 1, 1, n + g)]]
            for a0 in range(n + g):
                for b0 in range(a0):
                    cl.append([-sel(g, 0, a0), -sel(g + 1, 0, b0), rd])
                for a1 in range(a0):
                    for b1 in range(a1):
                        cl.append([-sel(g, 0, a0), -sel(g + 1, 0, a0), -sel(g, 1, a1), -sel(g + 1, 1, b1), rd])
    if extra: cl += extra(sel, isand, o1, o2, n)
    t0 = time.time()
    sols = []
    with Solver(name=solver, bootstrap_with=cl) as S:
        while True:
            ok = S.solve()
            dt = time.time() - t0
            if not ok:
                break
            m = set(x for x in S.get_model() if x > 0)
            C = []
            for g in range(s):
                ins = [w for k in (0, 1) for w in range(n + g) if sel(g, k, w) in m]
                C.append(('and' if isand(g) in m else 'or', ins))
            out1 = next(w for w in range(W) if o1(w) in m); out2 = next(w for w in range(W) if o2(w) in m)
            if not enum:
                return (C, out1, out2), dt
            sols.append((C, out1, out2))
            if len(sols) >= enum: break
            blk = [-sel(g, k, w) for g in range(s) for k in (0, 1) for w in range(n + g) if sel(g, k, w) in m]
            blk += [-isand(g) if isand(g) in m else isand(g) for g in range(s)]
            S.add_clause(blk)
    if enum: return sols, dt
    return None, dt


def run(C, x):
    Wv = list(x)
    for o, ins in C:
        Wv.append(Wv[ins[0]] & Wv[ins[1]] if o == 'and' else Wv[ins[0]] | Wv[ins[1]])
    return Wv


def verify(M, C, out1, out2):
    for u in range(4):
        for v in range(4):
            Wv = run(C, [int(i == u) for i in range(4)] + [int(j == v) for j in range(4)])
            t = (M >> (4 * u + v)) & 1
            assert Wv[out1] == t and Wv[out2] == 1 - t, (u, v)
    return True


if __name__ == '__main__':
    M, s = int(sys.argv[1]), int(sys.argv[2])
    sol = sys.argv[3] if len(sys.argv) > 3 else 'cadical195'
    sym = not (len(sys.argv) > 4 and sys.argv[4] == 'nosym')
    res, dt = solve(M, s, sol, sym)
    if res is None:
        print(M, s, 'UNSAT', f'{dt:.1f}s', flush=True)
    else:
        verify(M, *res)
        print(M, s, 'SAT', f'{dt:.1f}s', json.dumps(res), flush=True)
