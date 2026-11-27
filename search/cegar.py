#!/usr/bin/env python3
"""Row-subset refinement (CEGAR) on top of fullbasis2.
Usage: cegar.py n EDGES s [--extra=OR:a:b] [--mono] [--solver=cadical195] [--seed=k] [--log=path]
UNSAT on a row subset => UNSAT on all rows (sound for 'none exists').  SAT => check the circuit on all 2^n rows;
if wrong, add the failing rows and continue.  A SAT answer is final only when the circuit is correct on every row."""
import sys, time, random
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from fullbasis2 import build, decode
from pysat.solvers import Solver
from pysat.formula import IDPool

args = sys.argv[1:]
n = int(args[0]); E = [(int(e[0]), int(e[1])) for e in args[1].split(',')]; s = int(args[2])
extra = None; mono = False; sname = 'cadical195'; seed = 0
for a in args[3:]:
    if a.startswith('--extra='): op, x, y = a[8:].split(':'); extra = (op, int(x), int(y))
    elif a == '--mono': mono = True
    elif a.startswith('--solver='): sname = a[9:]
    elif a.startswith('--seed='): seed = int(a[7:])
R = 1 << n
f = lambda r: any((r >> u) & 1 and (r >> v) & 1 for u, v in E)

def sim(c, r):
    w = [bool((r >> i) & 1) for i in range(n)]
    if extra:
        op, a, b = extra; w.append((w[a] and w[b]) if op == 'AND' else (w[a] or w[b]))
    for _, op, ins in c:
        x = [w[i] for i in ins]; w.append(all(x) if op == 'AND' else any(x) if op == 'OR' else not x[0])
    return w[-1]

# start rows: edge pairs (minimal true) + maximal independent sets (maximal false)
T = [r for r in range(R) if f(r)]; F = [r for r in range(R) if not f(r)]
mint = [r for r in T if not any(q != r and q & r == q for q in T)]
maxf = [r for r in F if not any(q != r and q & r == r for q in F)]
rows = sorted(set(mint + maxf))
random.seed(seed)

# structure clauses once (rows=[]), then add row blocks incrementally with the same pool
cnf, pool, ni = build(n, E, s, extra, True, rows=[])
base = cnf.clauses + ([[-pool.id(('not', g))] for g in range(s)] if mono else [])
S = Solver(name=sname, bootstrap_with=base)
def add_rows(rs):
    c2, _, _ = build_rows(rs)
    for cl in c2: S.add_clause(cl)
def build_rows(rs):
    # rebuild only the row clauses for rs using the shared pool
    c, p, _ = build(n, E, s, extra, False, rows=rs) if False else (None, None, None)
    return row_clauses(rs), None, None
def row_clauses(rs):
    out = []
    sel = lambda g, k, w: pool.id(('s', g, k, w)); val = lambda g, r: pool.id(('v', g, r))
    inp = lambda g, k, r: pool.id(('i', g, k, r))
    tA = lambda g: pool.id(('and', g)); tO = lambda g: pool.id(('or', g)); tN = lambda g: pool.id(('not', g))
    def inval(w, r):
        if w < n: return bool((r >> w) & 1)
        op, a, b = extra; x, y = bool((r >> a) & 1), bool((r >> b) & 1)
        return (x and y) if op == 'AND' else (x or y)
    for r in rs:
        for g in range(s):
            for k in (0, 1):
                for w in range(ni + g):
                    if w < ni:
                        out.append([-sel(g, k, w), inp(g, k, r) if inval(w, r) else -inp(g, k, r)])
                    else:
                        out.append([-sel(g, k, w), -val(w - ni, r), inp(g, k, r)])
                        out.append([-sel(g, k, w), val(w - ni, r), -inp(g, k, r)])
            v, a, b = val(g, r), inp(g, 0, r), inp(g, 1, r)
            out += [[-tA(g), -v, a], [-tA(g), -v, b], [-tA(g), v, -a, -b],
                    [-tO(g), v, -a], [-tO(g), v, -b], [-tO(g), -v, a, b],
                    [-tN(g), v, a], [-tN(g), -v, -a]]
        out.append([val(s - 1, r)] if f(r) else [-val(s - 1, r)])
    return out

for cl in row_clauses(rows): S.add_clause(cl)
t0 = time.time(); it = 0
while True:
    it += 1
    ok = S.solve()
    if not ok:
        print(f'UNSAT n={n} s={s} rows={len(rows)} iters={it} time={time.time()-t0:.1f}s', flush=True); break
    c = decode(S.get_model(), pool, s, ni)
    bad = [r for r in range(R) if sim(c, r) != f(r)]
    if not bad:
        print(f'SAT n={n} s={s} rows={len(rows)} iters={it} time={time.time()-t0:.1f}s circuit={c}', flush=True); break
    add = bad if len(bad) <= 8 else random.sample(bad, 8)
    rows += add
    for cl in row_clauses(add): S.add_clause(cl)
    if it % 10 == 0: print(f'  iter {it}: rows={len(rows)} bad={len(bad)} t={time.time()-t0:.1f}s', flush=True)
