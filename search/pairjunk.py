#!/usr/bin/env python3
"""L-meta-4848 counterexample hunt: a triangle-free, 4-cycle-free graph with a LEAST monotone circuit in which some
AND gate is true at the pair input 1_uv of a NON-edge uv.

(Monotone2 minimal circuits have no constant or copy gates, so the search uses fan-in exactly 2 with distinct
inputs and every non-output gate read; least size m is found first by increasing s.)

Usage: pairjunk.py maxn [--nonbip]   (bipartite graphs are already covered by junktie.py: no junk AND at all)
"""
import sys, itertools, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from junktie import wl_hash, mis_list, encode, decode, evalc
from pysat.solvers import Solver


def girth5_graphs(maxn):
    out = []; level = [(2, ((0, 1),))]
    for n in range(2, maxn + 1):
        nxt = {}
        for _, E in level:
            out.append((n, list(E)))
            if n == maxn: continue
            adj = [set() for _ in range(n)]
            for u, v in E: adj[u].add(v); adj[v].add(u)
            for k in range(1, n + 1):
                for S in itertools.combinations(range(n), k):
                    if any(b in adj[a] or adj[a] & adj[b] for a, b in itertools.combinations(S, 2)): continue
                    E2 = tuple(E) + tuple((s, n) for s in S)
                    adj2 = [set(a) for a in adj] + [set(S)]
                    for s in S: adj2[s].add(n)
                    h = wl_hash(n + 1, adj2)
                    if h not in nxt: nxt[h] = (n + 1, E2)
        level = list(nxt.values())
    return out


def is_bip(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E: adj[u].add(v); adj[v].add(u)
    c = [-1] * n; c[0] = 0; st = [0]
    while st:
        v = st.pop()
        for u in adj[v]:
            if c[u] < 0: c[u] = 1 - c[v]; st.append(u)
            elif c[u] == c[v]: return False
    return True


def main():
    maxn = int(sys.argv[1]); nonbip = '--nonbip' in sys.argv
    G = [g for g in girth5_graphs(maxn) if len(g[1]) >= 2 and (not nonbip or not is_bip(*g))]
    print(f'{len(G)} graphs', flush=True)
    for n, E in G:
        M = mis_list(n, E); t0 = time.time()
        Es = set(map(frozenset, E))
        nonedges = [(1 << u) | (1 << v) for u, v in itertools.combinations(range(n), 2) if frozenset((u, v)) not in Es]
        s = n - 1
        while True:
            cl, pool = encode(n, E, s, M, want_junk=False)
            with Solver(name='cadical195', bootstrap_with=cl) as S:
                if S.solve(): break
            s += 1
        cl, pool = encode(n, E, s, M, want_junk=False)
        J = []
        for pi, p in enumerate(nonedges):     # extra rows: non-edge pairs (output must be 0: they are independent)
            ri = ('pair', pi)
            val = lambda w: pool.id(('pv', w, pi))
            for w in range(n):
                cl.append([val(w)] if (p >> w) & 1 else [-val(w)])
            for g in range(s):
                v = val(n + g); a = pool.id(('pa', g, pi)); b = pool.id(('pb', g, pi))
                for k, x in ((0, a), (1, b)):
                    for w in range(n + g):
                        sel = pool.id(('s', g, k, w))
                        cl += [[-sel, -val(w), x], [-sel, val(w), -x]]
                A = pool.id(('A', g))
                cl += [[-A, -v, a], [-A, -v, b], [-A, v, -a, -b], [A, v, -a], [A, v, -b], [A, -v, a, b]]
                j = pool.id(('pj', g, pi)); cl += [[-j, A], [-j, v]]; J.append(j)
        cl.append(J)
        with Solver(name='cadical195', bootstrap_with=cl) as S:
            ok = S.solve(); mdl = S.get_model() if ok else None
        tag = 'none'
        if ok:
            C = decode(mdl, pool, n, s)
            f = lambda x: any((x >> u) & 1 and (x >> v) & 1 for u, v in E)
            good = all(evalc(n, C, x)[-1] == f(x) for x in range(1 << n))
            bad = [(n + g, bin(p)) for g, (op, _) in enumerate(C) if op == 'AND' for p in nonedges if evalc(n, C, p)[n + g]]
            tag = f'COUNTEREXAMPLE verified={good} and-at-nonedge={bad[:4]} circuit={C}'
        print(f'n={n} E={E} least={s} bip={is_bip(n, E)}: {tag} ({time.time()-t0:.1f}s)', flush=True)


if __name__ == '__main__':
    main()
