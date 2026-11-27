#!/usr/bin/env python3
"""Conjunctive complexity test: is there a monotone circuit for f with <= k AND gates and FREE OR gates?

With ORs free, every wire is an OR of a subset of {variables, earlier AND gates}, so a circuit is k AND gates
a_i = OR(L_i) AND OR(R_i), L_i, R_i subsets of vars + {a_j : j < i}, and output = OR(O), O subset of vars + ANDs.
This is fully general (constants never help a non-constant monotone f).
Monotone correctness rows: f's minterms must give 1, maximal false points must give 0.

Usage: andcount.py GRAPH k [--dual] [--solver=cadical195]
  GRAPH: petersen | heawood | g11 | pg23 | c6 | c5 | c4 | p4 | k3 | er2 | g811 | bowtie | net
  --dual: use f^d = AND over edges (x_u OR x_v) (tests OR-complexity of f_G >= E-1 via k = E-2)
"""
import sys, json, time, itertools
from pysat.formula import IDPool
from pysat.solvers import Solver


def graph(name):
    if name == 'petersen':
        E = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
        return 10, E
    if name == 'heawood':
        E = [(i, (i + 1) % 14) for i in range(14)] + [(i, (i + 5) % 14) for i in range(0, 14, 2)]
        return 14, E
    if name == 'g11':
        return 11, [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
    if name == 'pg23':
        E = json.load(open('/home/ubuntu/pnp_hard/search/l650/edges.json'))
        E = [tuple(e) for e in E]
        return 1 + max(max(e) for e in E), E
    if name.startswith('c') and name[1:].isdigit():
        m = int(name[1:]); return m, [(i, (i + 1) % m) for i in range(m)]
    if name == 'p4': return 4, [(0, 1), (1, 2), (2, 3)]
    if name == 'k3': return 3, [(0, 1), (1, 2), (0, 2)]
    if name == 'er2':  # triangle t0 t1 t2, pendants t_i l_i (3,4,5), apex 6 on l_i
        return 7, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 6), (5, 6)]
    if name == 'g811':  # triangles 123,456, edge 14, 7~{2,6}, 8~{3,5} (0-based)
        return 8, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (6, 1), (6, 5), (7, 2), (7, 4)]
    if name == 'bowtie': return 5, [(0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (0, 4)]
    if name == 'net': return 6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)]
    raise SystemExit('unknown graph')


def has_c4(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E: adj[u].add(v); adj[v].add(u)
    return any(len(adj[a] & adj[b]) >= 2 for a in range(n) for b in range(a + 1, n))


def mis_list(n, E):
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    out = []
    def bk(R, P, X):  # maximal independent sets = maximal cliques of complement
        if not P and not X: out.append(R); return
        for v in range(n):
            if not (P >> v) & 1: continue
            nb = ~adj[v] & ((1 << n) - 1) & ~(1 << v)
            bk(R | 1 << v, P & nb, X & nb)
            P &= ~(1 << v); X |= 1 << v
    bk(0, (1 << n) - 1, 0)
    return out


def main():
    name, k = sys.argv[1], int(sys.argv[2])
    dual = '--dual' in sys.argv
    solver = next((a[9:] for a in sys.argv if a.startswith('--solver=')), 'cadical195')
    n, E = graph(name)
    full = (1 << n) - 1
    M = mis_list(n, E)
    edge_rows = [(1 << u) | (1 << v) for u, v in E]
    if not dual:
        ones, zeros = edge_rows, M
    else:  # f^d: minterms = minimal vertex covers = complements of MIS; max false = V - {u,v}
        ones, zeros = [full ^ I for I in M], [full ^ e for e in edge_rows]
    rows = [(r, 1) for r in ones] + [(r, 0) for r in zeros]
    tau = n - max(bin(I).count('1') for I in M)
    print(f'{name}: n={n} E={len(E)} tau={tau} C4={has_c4(n, E)} MIS={len(M)} rows={len(rows)} k={k} dual={dual}', flush=True)

    pool = IDPool(); cl = []
    W = n + k  # wires: vars then ANDs
    sL = lambda i, w: pool.id(('L', i, w)); sR = lambda i, w: pool.id(('R', i, w)); sO = lambda w: pool.id(('O', w))
    val = lambda w, r: pool.id(('v', w, r))
    iL = lambda i, r: pool.id(('iL', i, r)); iR = lambda i, r: pool.id(('iR', i, r))
    for i in range(k):
        # symmetry: L_i and R_i both nonempty
        cl.append([sL(i, w) for w in range(n + i)]); cl.append([sR(i, w) for w in range(n + i)])
    for ri, (r, want) in enumerate(rows):
        for w in range(n):
            cl.append([val(w, ri)] if (r >> w) & 1 else [-val(w, ri)])
        for i in range(k):
            for side, s, iv in (('L', sL, iL), ('R', sR, iR)):
                terms = []
                for w in range(n + i):
                    if w < n:
                        if (r >> w) & 1:
                            cl.append([-s(i, w), iv(i, ri)]); terms.append(s(i, w))
                    else:
                        t = pool.id(('t', side, i, w, ri))
                        cl += [[-t, s(i, w)], [-t, val(w, ri)], [t, -s(i, w), -val(w, ri)]]
                        cl.append([-t, iv(i, ri)]); terms.append(t)
                cl.append([-iv(i, ri)] + terms)
            a = val(n + i, ri)
            cl += [[-a, iL(i, ri)], [-a, iR(i, ri)], [a, -iL(i, ri), -iR(i, ri)]]
        if want:
            cl.append([pool.id(('o', w, ri)) for w in range(W)])
            for w in range(W):
                o = pool.id(('o', w, ri)); cl += [[-o, sO(w)], [-o, val(w, ri)]]
        else:
            for w in range(W):
                cl.append([-sO(w), -val(w, ri)])
    t0 = time.time()
    with Solver(name=solver, bootstrap_with=cl) as S:
        ok = S.solve()
        dt = time.time() - t0
        if not ok:
            print(f'UNSAT {name} k={k} dual={dual} {dt:.1f}s vars={pool.top} clauses={len(cl)}'); return
        m = set(l for l in S.get_model() if l > 0)
        wn = lambda w: f'x{w}' if w < n else f'a{w - n}'
        print(f'SAT {name} k={k} dual={dual} {dt:.1f}s')
        for i in range(k):
            Ls = [wn(w) for w in range(n + i) if sL(i, w) in m]; Rs = [wn(w) for w in range(n + i) if sR(i, w) in m]
            print(f'  a{i} = OR{Ls} AND OR{Rs}')
        print('  out = OR', [wn(w) for w in range(W) if sO(w) in m])


if __name__ == '__main__':
    main()
