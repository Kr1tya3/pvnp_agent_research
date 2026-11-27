#!/usr/bin/env python3
"""L-meta-3678 counterexample hunt: a bipartite graph (4-cycles allowed) whose least monotone AND/OR fan-in-2
circuit size is strictly below the least size of an AND-depth-one circuit (no AND gate strictly inside the cone
of another AND gate).

For each connected bipartite graph: m = least general size (increasing s, every non-output gate read, distinct
inputs: WLOG for least circuits), then test whether an AND-depth-one circuit of size m exists.

Usage: andepth.py maxn part nparts [--minn=N]
"""
import sys, itertools, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
from junktie import wl_hash, mis_list, encode, decode, evalc
from pysat.solvers import Solver


def bip_graphs(maxn):
    out = []
    level = [(2, ((0, 1),))]
    for n in range(2, maxn + 1):
        nxt = {}
        for _, E in level:
            out.append((n, list(E)))
            if n == maxn: continue
            adj = [set() for _ in range(n)]
            for u, v in E: adj[u].add(v); adj[v].add(u)
            colour = [-1] * n; colour[0] = 0; st = [0]
            while st:
                v = st.pop()
                for u in adj[v]:
                    if colour[u] < 0: colour[u] = 1 - colour[v]; st.append(u)
            for k in range(1, n + 1):
                for S in itertools.combinations(range(n), k):
                    if len({colour[s] for s in S}) > 1: continue
                    E2 = tuple(E) + tuple((s, n) for s in S)
                    adj2 = [set(a) for a in adj] + [set(S)]
                    for s in S: adj2[s].add(n)
                    h = wl_hash(n + 1, adj2)
                    if h not in nxt: nxt[h] = (n + 1, E2)
        level = list(nxt.values())
    return out


def solve(n, E, s, M, depth1):
    cl, pool = encode(n, E, s, M, want_junk=False)
    if depth1:
        isA = lambda g: pool.id(('A', g)); sel = lambda g, k, w: pool.id(('s', g, k, w))
        d = lambda g: pool.id(('d', g))   # cone of gate g (incl. g) contains an AND
        for g in range(s):
            cl.append([-isA(g), d(g)])
            for k in (0, 1):
                for h in range(g):
                    cl.append([-sel(g, k, n + h), -d(h), d(g)])        # d propagates up
                    cl.append([-isA(g), -sel(g, k, n + h), -d(h)])     # an AND reads no AND-containing wire
    with Solver(name='cadical195', bootstrap_with=cl) as S:
        ok = S.solve()
        return (decode(S.get_model(), pool, n, s) if ok else None)


def main():
    maxn, part, nparts = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    minn = next((int(a[7:]) for a in sys.argv if a.startswith('--minn=')), 3)
    G = [g for g in bip_graphs(maxn) if g[0] >= minn and len(g[1]) >= 2]
    done = set()
    for a in sys.argv:
        if a.startswith('--skip='):
            for line in open(a[7:]):
                if 'least=' in line and line.startswith('n='): done.add(line.split(' least=')[0])
    G = [g for g in G if f'n={g[0]} E={g[1]}' not in done]
    G = G[part::nparts]
    print(f'part {part}/{nparts}: {len(G)} graphs', flush=True)
    for n, E in G:
        M = mis_list(n, E); t0 = time.time()
        s = n - 1
        while True:
            C = solve(n, E, s, M, False)
            if C: break
            s += 1
        D = solve(n, E, s, M, True)
        f = lambda x: any((x >> u) & 1 and (x >> v) & 1 for u, v in E)
        ok = all(evalc(n, C, x)[-1] == f(x) for x in range(1 << n))
        tag = 'depth1 OK' if D else 'COUNTEREXAMPLE (no AND-depth-one circuit at least size)'
        print(f'n={n} E={E} least={s} verified={ok}: {tag} ({time.time()-t0:.1f}s)', flush=True)
        if not D:
            for g, (op, ins) in enumerate(C):
                print(f'   w{n+g} = {op}{ins}', flush=True)


if __name__ == '__main__':
    main()
