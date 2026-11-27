#!/usr/bin/env python3
"""Full-basis (AND/OR fan-in 2, NOT fan-in 1) circuit search, NOT gates counted.

Usage: fullbasis.py n EDGES s out.cnf [--extra=OR:a:b|AND:a:b]
  n      number of variables
  EDGES  like 01,12,23  (f = OR over edges of x_u AND x_v)
  s      number of gates to search (output = last gate; copy gates AND(a,a) allowed, so <= s is covered)
  --extra  a free extra input wire n (the 'first gate' of L-meta-651 cuts), e.g. OR:0:2

Wires: 0..n-1 variables, [n = extra], then gates. All 2^n rows (no monotone row reduction).
Writes DIMACS; decode a model with decode() below.
"""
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


if __name__ == '__main__':
    n = int(sys.argv[1]); edges = [(int(e[0]), int(e[1])) for e in sys.argv[2].split(',')]
    s = int(sys.argv[3]); outp = sys.argv[4]
    extra = None
    sb = '--nosb' not in sys.argv
    for a in sys.argv[5:]:
        if a.startswith('--extra='):
            op, x, y = a[8:].split(':'); extra = (op, int(x), int(y))
    cnf, pool, ni = build(n, edges, s, extra, sb)
    cnf.to_file(outp)
    print('vars', cnf.nv, 'clauses', len(cnf.clauses), file=sys.stderr)
