#!/usr/bin/env python3
"""L-meta-982 shard search (self-contained).
Usage: l982_shard.py <shard 0..30> [--solver=cadical195]   (--size=N: validation runs only)

Shard k = one graph of the shard_spec (table below, copied from the desk). Claim of the step for that graph:
no circuit of AND, OR (fan-in <= 2) and NOT gates with at most bound-1 gates computes its edge function
(PEqualNP.MetaComplexity.HasCircuitSize ... t -> bound <= t).

Search: s = bound-1 gate slots, output = last gate, copies allowed as a padding suffix (so <= s gates is
covered). Constant gates, copies elsewhere, 1-input AND/OR, 2-input NOT and reads of unbuilt wires can be removed
from a least circuit without growing it, so binary AND/OR + unary NOT is exhaustive. Symmetry breaking
(sound): canonical topological order, no double NOT, every non-output gate read. Rows: CEGAR on row subsets
(UNSAT on a subset implies UNSAT on all 2^n rows; a SAT answer is accepted only if correct on all rows).
Prints EXHAUSTED (no circuit) or FOUND <circuit>.
"""
import sys, time
SHARDS = [
    (0, 'n6-025', 6, [[0, 1], [0, 2], [0, 3], [1, 2], [3, 4], [3, 5], [4, 5]], 10),
    (1, 'n7-032', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [3, 4], [5, 6]], 10),
    (2, 'n7-034', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [3, 5], [4, 6]], 10),
    (3, 'n7-040', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [3, 5], [4, 6]], 10),
    (4, 'n7-042', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [3, 4], [3, 5], [4, 6]], 10),
    (5, 'n7-044', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [3, 4], [4, 5], [5, 6]], 10),
    (6, 'n7-045', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [4, 5], [4, 6], [5, 6]], 10),
    (7, 'n7-047', 7, [[0, 1], [0, 2], [0, 3], [1, 4], [2, 5], [3, 6], [4, 5]], 10),
    (8, 'n7-050', 7, [[0, 1], [0, 2], [1, 3], [2, 4], [3, 5], [4, 6], [5, 6]], 10),
    (9, 'n7-051', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [1, 2], [3, 4]], 10),
    (10, 'n7-052', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1, 6], [3, 4]], 10),
    (11, 'n7-053', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [3, 4], [5, 6]], 11),
    (12, 'n7-054', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [1, 6], [3, 4]], 10),
    (13, 'n7-055', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [2, 6], [3, 4]], 11),
    (14, 'n7-056', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [3, 4], [3, 6]], 10),
    (15, 'n7-057', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [3, 4], [5, 6]], 11),
    (16, 'n7-058', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [3, 6], [5, 6]], 10),
    (17, 'n7-059', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [3, 5], [3, 6], [5, 6]], 11),
    (18, 'n7-060', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [3, 5], [4, 6], [5, 6]], 11),
    (19, 'n7-061', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [2, 5], [3, 6], [4, 6]], 11),
    (20, 'n7-062', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [3, 5], [3, 6], [4, 5]], 11),
    (21, 'n7-063', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [3, 5], [3, 6], [5, 6]], 11),
    (22, 'n7-064', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [3, 5], [4, 5], [5, 6]], 10),
    (23, 'n7-065', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [3, 5], [4, 6], [5, 6]], 11),
    (24, 'n7-066', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [3, 4], [4, 5], [4, 6], [5, 6]], 11),
    (25, 'n7-067', 7, [[0, 1], [0, 2], [0, 3], [1, 4], [2, 5], [3, 6], [4, 5], [4, 6]], 11),
    (26, 'n7-068', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [1, 2], [3, 4], [5, 6]], 12),
    (27, 'n7-069', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [1, 6], [3, 4], [5, 6]], 12),
    (28, 'n7-070', 7, [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [3, 4], [3, 6], [5, 6]], 12),
    (29, 'n7-071', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [2, 5], [3, 6], [4, 6], [5, 6]], 12),
    (30, 'n7-072', 7, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [3, 5], [3, 6], [4, 5], [5, 6]], 12)
]

import sys, itertools
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType


def build(n, edges, s, extra=None, sb=True, rows=None):
    pool = IDPool()
    cnf = CNF()
    R = 1 << n
    ni = n + (1 if extra else 0)          # number of input wires
    W = ni + s

    def f(r):
        return any((r >> u) & 1 and (r >> v) & 1 for u, v in edges)

    def inval(w, r):
        if w < n:
            return bool((r >> w) & 1)
        op, a, b = extra
        x, y = bool((r >> a) & 1), bool((r >> b) & 1)
        return (x and y) if op == 'AND' else (x or y)

    val = lambda g, r: pool.id(('v', g, r))           # value of gate g (0-based) on row r
    sel = lambda g, k, w: pool.id(('s', g, k, w))     # input k of gate g reads wire w
    tA = lambda g: pool.id(('and', g))
    tO = lambda g: pool.id(('or', g))
    tN = lambda g: pool.id(('not', g))
    inp = lambda g, k, r: pool.id(('i', g, k, r))     # value of input k of gate g on row r

    for g in range(s):
        cnf.extend(CardEnc.equals([tA(g), tO(g), tN(g)], 1, vpool=pool, encoding=EncType.pairwise).clauses)
        for k in (0, 1):
            cand = [sel(g, k, w) for w in range(ni + g)]
            cnf.extend(CardEnc.equals(cand, 1, vpool=pool, encoding=EncType.seqcounter if len(cand) > 6 else EncType.pairwise).clauses)
        # symmetry: input0 <= input1 for AND/OR; NOT: input1 := input0 (fix it)
        for w0 in range(ni + g):
            for w1 in range(w0):
                cnf.append([-sel(g, 0, w0), -sel(g, 1, w1)])
        for w in range(ni + g):
            cnf.append([-tN(g), -sel(g, 0, w), sel(g, 1, w)])
        # no NOT of NOT (double negation is wasteful)
        for h in range(g):
            cnf.append([-tN(g), -sel(g, 0, ni + h), -tN(h)])

    # every gate except the last is read by some later gate (unused gates can be deleted, then pad with copies at the
    # END: padding = last gate copies; a copy chain is used, so this is still exhaustive for size <= s)
    for g in range(s - 1):
        readers = [sel(h, k, ni + g) for h in range(g + 1, s) for k in (0, 1)]
        cnf.append(readers)

    if sb:
        # copy(g): AND reading the same wire twice. Copies only read the previous gate and form a suffix.
        cp = lambda g: pool.id(('copy', g))
        for g in range(s):
            for w in range(ni + g):
                cnf.append([-sel(g, 0, w), -sel(g, 1, w), tN(g), cp(g)])     # AND/OR(w,w) is a copy
                cnf.append([-cp(g), -sel(g, 0, w), sel(g, 1, w)])
            cnf.append([-cp(g), tA(g)])
            cnf.append([-cp(g)] + ([sel(g, 0, ni + g - 1)] if g > 0 else []))   # reads the previous gate
            if g + 1 < s:
                cnf.append([-cp(g), cp(g + 1)])
        # canonical order: if gate g+1 does not read gate g, then (hi, lo) of g <=lex (hi, lo) of g+1.
        # (input 1 is the larger index; g+1 reads g iff its input 1 is wire ni+g.)
        ge = lambda g, a: pool.id(('ge0', g, a))       # input 0 of gate g has index >= a
        for g in range(s):
            for a in range(ni + g):
                cnf.append([-ge(g, a)] + [sel(g, 0, w) for w in range(a, ni + g)])
                for w in range(a, ni + g):
                    cnf.append([ge(g, a), -sel(g, 0, w)])
        for g in range(s - 1):
            for w in range(ni + g):
                for w2 in range(w):
                    cnf.append([-sel(g, 1, w), -sel(g + 1, 1, w2)])
                for b in range(w + 1):
                    if b + 1 <= w:
                        cnf.append([-sel(g, 1, w), -sel(g + 1, 1, w), -sel(g + 1, 0, b), -ge(g, b + 1)])

    for r in (range(R) if rows is None else rows):
        for g in range(s):
            for k in (0, 1):
                for w in range(ni + g):
                    if w < ni:
                        lit = inp(g, k, r) if inval(w, r) else -inp(g, k, r)
                        cnf.append([-sel(g, k, w), lit])
                    else:
                        cnf.append([-sel(g, k, w), -val(w - ni, r), inp(g, k, r)])
                        cnf.append([-sel(g, k, w), val(w - ni, r), -inp(g, k, r)])
            v, a, b = val(g, r), inp(g, 0, r), inp(g, 1, r)
            # AND
            cnf.extend([[-tA(g), -v, a], [-tA(g), -v, b], [-tA(g), v, -a, -b]])
            # OR
            cnf.extend([[-tO(g), v, -a], [-tO(g), v, -b], [-tO(g), -v, a, b]])
            # NOT
            cnf.extend([[-tN(g), v, a], [-tN(g), -v, -a]])
        cnf.append([val(s - 1, r)] if f(r) else [-val(s - 1, r)])
    return cnf, pool, ni


def decode(model, pool, s, ni):
    m = set(l for l in model if l > 0)
    out = []
    for g in range(s):
        op = 'AND' if pool.id(('and', g)) in m else 'OR' if pool.id(('or', g)) in m else 'NOT'
        ins = [w for k in (0, 1) for w in range(ni + g) if pool.id(('s', g, k, w)) in m]
        out.append((ni + g, op, ins))
    return out



def main():
    from pysat.solvers import Solver
    k = int(sys.argv[1]); sname = 'cadical195'
    kk, name, n, E, bound = SHARDS[k]; assert kk == k
    E = [tuple(e) for e in E]; s = bound - 1; R = 1 << n
    for a in sys.argv[2:]:
        if a.startswith('--solver='): sname = a[9:]
        if a.startswith('--size='): s = int(a[7:])     # validation only (e.g. --size=bound must be FOUND)
    f = lambda r: any((r >> u) & 1 and (r >> v) & 1 for u, v in E)
    T = [r for r in range(R) if f(r)]; F = [r for r in range(R) if not f(r)]
    rows = sorted(set([r for r in T if not any(q != r and q & r == q for q in T)] +
                      [r for r in F if not any(q != r and q & r == r for q in F)]))
    cnf, pool, ni = build(n, E, s, None, True, rows=rows)
    S = Solver(name=sname, bootstrap_with=cnf.clauses)
    def sim(c, r):
        w = [bool((r >> i) & 1) for i in range(n)]
        for _, op, ins in c:
            x = [w[i] for i in ins]; w.append(all(x) if op == 'AND' else any(x) if op == 'OR' else not x[0])
        return w[-1]
    t0 = time.time(); it = 0
    while True:
        it += 1
        if not S.solve():
            print(f'EXHAUSTED shard {k} {name}: no circuit with <= {s} gates (rows {len(rows)}, iters {it}, {time.time()-t0:.1f}s, {sname})', flush=True); return
        c = decode(S.get_model(), pool, s, ni)
        bad = [r for r in range(R) if sim(c, r) != f(r)]
        if not bad:
            print(f'FOUND shard {k} {name}: circuit with {s} gates: {c}', flush=True); return
        new = bad[:8]; rows += new
        for cl in row_block(pool, n, E, s, ni, new): S.add_clause(cl)

def row_block(pool, n, E, s, ni, rs):
    f = lambda r: any((r >> u) & 1 and (r >> v) & 1 for u, v in E)
    sel = lambda g, k, w: pool.id(('s', g, k, w)); val = lambda g, r: pool.id(('v', g, r))
    inp = lambda g, k, r: pool.id(('i', g, k, r))
    tA = lambda g: pool.id(('and', g)); tO = lambda g: pool.id(('or', g)); tN = lambda g: pool.id(('not', g))
    out = []
    for r in rs:
        for g in range(s):
            for k in (0, 1):
                for w in range(ni + g):
                    if w < ni:
                        out.append([-sel(g, k, w), inp(g, k, r) if (r >> w) & 1 else -inp(g, k, r)])
                    else:
                        out.append([-sel(g, k, w), -val(w - ni, r), inp(g, k, r)])
                        out.append([-sel(g, k, w), val(w - ni, r), -inp(g, k, r)])
            v, a, b = val(g, r), inp(g, 0, r), inp(g, 1, r)
            out += [[-tA(g), -v, a], [-tA(g), -v, b], [-tA(g), v, -a, -b], [-tO(g), v, -a], [-tO(g), v, -b],
                    [-tO(g), -v, a, b], [-tN(g), v, a], [-tN(g), -v, -a]]
        out.append([val(s - 1, r)] if f(r) else [-val(s - 1, r)])
    return out

if __name__ == '__main__':
    main()
