#!/usr/bin/env python3
"""L-meta-650 witness hunt: monotone AND/OR fan-in-2 circuit with <= s gates for the PG(2,3) incidence function.
Monotone circuit == f  iff  1 on every edge input and 0 on every maximal independent set (MIS).
CEGAR: solve on edge rows + a growing MIS subset; check candidates on ALL MIS with bitsets; add violators.
Usage: l650.py s seed [--solver=cadical195]"""
import sys, json, time, random
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from fullbasis2 import build, decode
from pysat.solvers import Solver
s = int(sys.argv[1]); seed = int(sys.argv[2]); sname = 'cadical195'
for a in sys.argv[3:]:
    if a.startswith('--solver='): sname = a[9:]
E = [tuple(e) for e in json.load(open('/home/ubuntu/pnp_hard/search/l650/edges.json'))]; n = 26
adj = [0] * n
for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
# maximal independent sets = maximal cliques of the complement (Bron-Kerbosch with pivot)
full = (1 << n) - 1
nadj = [(full ^ adj[v]) & ~(1 << v) for v in range(n)]
MIS = []
def bk(R, P, X):
    if not P and not X: MIS.append(R); return
    piv = max(range(n), key=lambda u: bin(P & nadj[u]).count('1') if (P | X) >> u & 1 else -1)
    cand = P & ~nadj[piv]
    while cand:
        v = (cand & -cand).bit_length() - 1; cand &= cand - 1
        bk(R | 1 << v, P & nadj[v], X & nadj[v]); P &= ~(1 << v); X |= 1 << v
bk(0, full, 0)
print(f'MIS: {len(MIS)}', flush=True)
edgerows = [(1 << u) | (1 << v) for u, v in E]
allrows = edgerows + MIS                     # target: 1 on edgerows, 0 on MIS
# bitset per input variable over allrows
var = [sum(1 << i for i, r in enumerate(allrows) if r >> v & 1) for v in range(n)]
target = (1 << len(edgerows)) - 1
def check(c):
    w = list(var)
    for _, op, ins in c:
        a, b = w[ins[0]], w[ins[1]]
        w.append(a & b if op == 'AND' else a | b)
    bad = w[-1] ^ target
    return [allrows[i] for i in range(len(allrows)) if bad >> i & 1]
random.seed(seed)
rows = edgerows + random.sample(MIS, min(60, len(MIS)))
cnf, pool, ni = build(n, E, s, None, True, rows=rows)
S = Solver(name=sname, bootstrap_with=cnf.clauses + [[-pool.id(('not', g))] for g in range(s)])
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/l982')
src = open('/home/ubuntu/pnp_hard/search/l982/l982_shard.py').read()
ns = {}; exec(src[src.index('def row_block'):src.index("if __name__")], ns); row_block = ns['row_block']
t0 = time.time(); it = 0
while True:
    it += 1
    if not S.solve():
        print(f'UNSAT on {len(rows)} rows (s={s}) after {it} iters, {time.time()-t0:.0f}s', flush=True); break
    c = decode(S.get_model(), pool, s, ni)
    bad = check(c)
    if not bad:
        print(f'WITNESS s={s}: {c}', flush=True); json.dump(c, open(f'witness_s{s}_seed{seed}.json', 'w')); break
    new = random.sample(bad, min(20, len(bad))); rows += new
    for cl in row_block(pool, n, E, s, ni, new): S.add_clause(cl)
    print(f'iter {it}: rows {len(rows)}, bad {len(bad)}, {time.time()-t0:.0f}s', flush=True)
