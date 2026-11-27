#!/usr/bin/env python3
"""Generate a proof of a positive 'Table 2' six-input row (each AND/OR/NOT circuit has an AND/OR one no larger)
by the merged signed-search route of L_meta_13269 (template copied verbatim; only the instance data changes).
Usage: gen.py NAME A B out.lean      (NAME like L_meta_17091; table = A * 2^32 + B)"""
import sys, itertools
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/t2')
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

NAME, A, B, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
T = A * 2 ** 32 + B
n = 6
f = lambda r: (T >> r) & 1


def circuit_search(s, rows, signed):
    """monotone (AND/OR, two distinct inputs) circuit of s gates exact on rows, or (signed=True) circuits whose gates are
    x&y, x|y, x&~y, y&~x and whose output equals f or its complement on rows."""
    pool = IDPool(); cl = []
    sel = lambda g, k, w: pool.id(('s', g, k, w)); op = lambda g, o: pool.id(('o', g, o)); val = lambda w, r: pool.id(('v', w, r))
    ops = ['and', 'or'] + (['andn', 'nand'] if signed else [])
    for g in range(s):
        cl += CardEnc.equals([op(g, o) for o in ops], 1, vpool=pool, encoding=EncType.pairwise).clauses
        for k in (0, 1):
            cl += CardEnc.equals([sel(g, k, w) for w in range(n + g)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
        for w0 in range(n + g):
            for w1 in range(w0 + 1): cl.append([-sel(g, 0, w0), -sel(g, 1, w1)])
    flip = pool.id('flip')
    for r in rows:
        for w in range(n): cl.append([val(w, r)] if (r >> w) & 1 else [-val(w, r)])
        for g in range(s):
            v = val(n + g, r); a = pool.id(('a', g, r)); b = pool.id(('b', g, r))
            for k, x in ((0, a), (1, b)):
                for w in range(n + g): cl += [[-sel(g, k, w), -val(w, r), x], [-sel(g, k, w), val(w, r), -x]]
            Aa, O = op(g, 'and'), op(g, 'or')
            cl += [[-Aa, -v, a], [-Aa, -v, b], [-Aa, v, -a, -b], [-O, v, -a], [-O, v, -b], [-O, -v, a, b]]
            if signed:
                N1, N2 = op(g, 'andn'), op(g, 'nand')   # a & ~b ; b & ~a
                cl += [[-N1, -v, a], [-N1, -v, -b], [-N1, v, -a, b], [-N2, -v, b], [-N2, -v, -a], [-N2, v, -b, a]]
        o = val(n + s - 1, r)
        if signed: cl += ([[-flip, o], [flip, -o]] if not f(r) else [[flip, o], [-flip, -o]]) if False else ([[o, flip], [-o, -flip]] if f(r) else [[-o, flip], [o, -flip]])
        else: cl.append([o] if f(r) else [-o])
    with Solver(name='cadical195', bootstrap_with=cl) as S:
        if not S.solve(): return None
        m = set(x for x in S.get_model() if x > 0); C = []
        for g in range(s):
            o = next(o for o in ops if op(g, o) in m)
            C.append((o, [w for k in (0, 1) for w in range(n + g) if sel(g, k, w) in m]))
        return C


# 1. monotone minimum and witness
allrows = list(range(64))
for m in range(5, 11):
    W = circuit_search(m, allrows, False)
    if W: break
print('monotone minimum', m, W, flush=True)
N = m - 2
# 2. the 64 pairs: each point with its nearest point of the other kind, then the closest remaining pairs
Tp = [r for r in allrows if f(r)]; Fp = [r for r in allrows if not f(r)]
d = lambda a, b: bin(a ^ b).count('1')
pairs = []
for p in allrows:
    other = Fp if f(p) else Tp
    q = min(other, key=lambda q: (d(p, q), q))
    pr = (p, q) if f(p) else (q, p)
    if pr not in pairs: pairs.append(pr)
rest = sorted(((d(t, u), t, u) for t in Tp for u in Fp if (t, u) not in pairs))
for _, t, u in rest:
    if len(pairs) >= 64: break
    pairs.append((t, u))
pairs = pairs[:64]
assert len(pairs) == 64
# 3. check: no signed circuit with N binary gates agrees with f (up to complement) on the sample points
sample = sorted({p for pr in pairs for p in pr})
S = circuit_search(N, sample, True)
print('signed search with', N, 'gates on the sample:', 'FOUND (pairs too weak)' if S else 'none', flush=True)
if S: sys.exit(2)
words = []
for i in range(n):
    w = 0
    for j, (t, u) in enumerate(pairs):
        w |= ((t >> i) & 1) << j
        w |= ((u >> i) & 1) << (64 + j)
    words.append(w)
# 4. fill the template
src = open('/home/ubuntu/pnp_hard/search/signed/template13269.lean').read()
src = src.replace('L_meta_13269', NAME)
src = src.replace('3903375496 * 2 ^ 32 + 3903375360', f'{A} * 2 ^ 32 + {B}')
import re
src = re.sub(r'def inputs : List W := \[[^\]]*\]', 'def inputs : List W := [' + ', '.join(f'0x{w:032x}' for w in words) + ']', src)
src = src.replace('search 6 inputs = false', f'search {N} inputs = false')
src = src.replace('build basicOps t 6 inputs.toFinset) : False', f'build basicOps t {N} inputs.toFinset) : False')
src = src.replace('search_complete ht 6 inputs', f'search_complete ht {N} inputs')
src = src.replace('bound_from_impossible 6 ', f'bound_from_impossible {N} ')
src = src.replace('-- The monotone circuit with 8 gates.', f'-- The monotone circuit with {m} gates.')
wl = ', '.join(f'⟨.{o}, [{a}, {b}]⟩' for o, (a, b) in W)
src = re.sub(r'def witness : Circuit := ⟨\[.*\], \d+⟩', f'def witness : Circuit := ⟨[{wl}], {n + m - 1}⟩', src)
src = src.replace('change 8 ≤ s', f'change {m} ≤ s')
open(out, 'w').write(src)
print('wrote', out, 'm', m, 'N', N)
