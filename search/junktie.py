#!/usr/bin/env python3
"""Search small bipartite C4-free connected graphs for a LEAST monotone AND/OR circuit (fan-in exactly 2, distinct
inputs, every non-output gate read) of size E+tau-1 that contains a JUNK AND gate (true on some independent set).

Such a circuit (after hoisting clean OR-inputs to the top, which keeps size and the AND gates) would be a least,
top-stuck circuit that is not two-level: a counterexample to L-meta-2846's statement, when E+tau-1 is the minimum
(proved for forests; check s-1 UNSAT otherwise).

Usage: junktie.py maxn [--solver=cadical195] [--trees-only|--cyclic-only]
"""
import sys, itertools, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def wl_hash(n, adj):
    col = [len(adj[v]) for v in range(n)]
    for _ in range(n):
        sig = [(col[v], tuple(sorted(col[u] for u in adj[v]))) for v in range(n)]
        m = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [m[s] for s in sig]
        if len(set(new)) == len(set(col)):
            col = new; break
        col = new
    return (n, tuple(sorted(sig)))


def graphs(maxn):
    """Connected bipartite C4-free graphs by vertex addition, deduplicated by colour refinement."""
    seen = set(); out = []
    level = [(2, ((0, 1),))]
    for n in range(2, maxn + 1):
        nxt = {}
        for _, E in level:
            adj = [set() for _ in range(n)]
            for u, v in E: adj[u].add(v); adj[v].add(u)
            out.append((n, list(E)))
            if n == maxn: continue
            # add vertex n adjacent to a nonempty independent set S with pairwise no common neighbour (C4-free),
            # all S on one side (bipartite: S must be in one colour class)
            colour = [-1] * n; colour[0] = 0; st = [0]
            while st:
                v = st.pop()
                for u in adj[v]:
                    if colour[u] < 0: colour[u] = 1 - colour[v]; st.append(u)
            for k in range(1, n + 1):
                for S in itertools.combinations(range(n), k):
                    if len({colour[s] for s in S}) > 1: continue
                    if any(len(adj[a] & adj[b]) > 0 for a, b in itertools.combinations(S, 2)): continue
                    E2 = tuple(E) + tuple((s, n) for s in S)
                    adj2 = [set(a) for a in adj] + [set(S)]
                    for s in S: adj2[s].add(n)
                    h = wl_hash(n + 1, adj2)
                    if h not in nxt: nxt[h] = (n + 1, E2)
        level = list(nxt.values())
    return out


def mis_list(n, E):
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    out = []
    def bk(R, P, X):
        if not P and not X: out.append(R); return
        for v in range(n):
            if not (P >> v) & 1: continue
            nb = ~adj[v] & ((1 << n) - 1) & ~(1 << v)
            bk(R | 1 << v, P & nb, X & nb)
            P &= ~(1 << v); X |= 1 << v
    bk(0, (1 << n) - 1, 0)
    return out


def encode(n, E, s, M, want_junk=True):
    pool = IDPool(); cl = []
    rows = [((1 << u) | (1 << v), 1) for u, v in E] + [(I, 0) for I in M]
    sel = lambda g, k, w: pool.id(('s', g, k, w)); isA = lambda g: pool.id(('A', g))
    val = lambda w, r: pool.id(('v', w, r))
    for g in range(s):
        W = n + g
        for k in (0, 1):
            cl += CardEnc.equals([sel(g, k, w) for w in range(W)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
        for w0 in range(W):          # input0 < input1 (distinct inputs)
            for w1 in range(w0 + 1):
                cl.append([-sel(g, 0, w0), -sel(g, 1, w1)])
    for g in range(s - 1):
        cl.append([sel(h, k, n + g) for h in range(g + 1, s) for k in (0, 1)])
    for ri, (r, want) in enumerate(rows):
        for w in range(n):
            cl.append([val(w, ri)] if (r >> w) & 1 else [-val(w, ri)])
        for g in range(s):
            v = val(n + g, ri); a = pool.id(('a', g, ri)); b = pool.id(('b', g, ri))
            for k, x in ((0, a), (1, b)):
                for w in range(n + g):
                    cl += [[-sel(g, k, w), -val(w, ri), x], [-sel(g, k, w), val(w, ri), -x]]
            cl += [[-isA(g), -v, a], [-isA(g), -v, b], [-isA(g), v, -a, -b]]
            cl += [[isA(g), v, -a], [isA(g), v, -b], [isA(g), -v, a, b]]
        cl.append([val(n + s - 1, ri)] if want else [-val(n + s - 1, ri)])
    if want_junk:
        J = []
        for g in range(s):
            for ri, (r, want) in enumerate(rows):
                if not want:
                    j = pool.id(('j', g, ri)); cl += [[-j, isA(g)], [-j, val(n + g, ri)]]; J.append(j)
        cl.append(J)
    return cl, pool


def decode(model, pool, n, s):
    m = set(l for l in model if l > 0); C = []
    for g in range(s):
        ins = [w for k in (0, 1) for w in range(n + g) if pool.id(('s', g, k, w)) in m]
        C.append(('AND' if pool.id(('A', g)) in m else 'OR', ins))
    return C


def evalc(n, C, x):
    w = [(x >> i) & 1 for i in range(n)]
    for op, (a, b) in C:
        w.append(w[a] & w[b] if op == 'AND' else w[a] | w[b])
    return w


def main():
    maxn = int(sys.argv[1]); solver = next((a[9:] for a in sys.argv if a.startswith('--solver=')), 'cadical195')
    trees = '--trees-only' in sys.argv; cyc = '--cyclic-only' in sys.argv
    G = graphs(maxn)
    print(f'{len(G)} graphs', flush=True)
    for n, E in G:
        if len(E) < 3: continue
        tree = len(E) == n - 1
        if (trees and not tree) or (cyc and tree): continue
        M = mis_list(n, E); tau = n - max(bin(I).count('1') for I in M); s = len(E) + tau - 1
        t0 = time.time()
        cl, pool = encode(n, E, s, M)
        with Solver(name=solver, bootstrap_with=cl) as S:
            ok = S.solve(); mdl = S.get_model() if ok else None
        dt = time.time() - t0
        if not ok:
            print(f'n={n} E={E} s={s} tree={tree}: no junk tie ({dt:.1f}s)', flush=True); continue
        C = decode(mdl, pool, n, s)
        f = lambda x: any((x >> u) & 1 and (x >> v) & 1 for u, v in E)
        good = all(evalc(n, C, x)[-1] == f(x) for x in range(1 << n))
        junk = [n + g for g, (op, _) in enumerate(C) if op == 'AND' and any(evalc(n, C, I)[n + g] for I in M)]
        print(f'n={n} E={E} s={s} tree={tree}: JUNK TIE verified={good} junk={junk} ({dt:.1f}s)', flush=True)
        for g, (op, ins) in enumerate(C):
            print(f'   w{n+g} = {op}{ins}', flush=True)


if __name__ == '__main__':
    main()
