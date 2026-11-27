import sys, itertools, time
from pysat.solvers import Solver

# graph: points 0..np-1, lines np..np+nl-1 ; edges list of (p, l) with l in 0..nl-1
def analyze(np_, nl, edges):
    n = np_ + nl
    E = [(p, np_ + l) for p, l in edges]
    adj = [0] * n
    for a, b in E:
        adj[a] |= 1 << b; adj[b] |= 1 << a
    indep = lambda m: all(not (m >> a & 1 and m >> b & 1) for a, b in E)
    ind = [m for m in range(1 << n) if indep(m)]
    S = set(ind)
    maxind = [m for m in ind if all((m | (1 << v)) not in S for v in range(n) if not m >> v & 1)]
    tau = min(bin(m).count('1') for m in range(1 << n) if all(m >> a & 1 or m >> b & 1 for a, b in E))
    rows = [((1 << a) | (1 << b), 1) for a, b in E] + [(m, 0) for m in maxind]
    return n, rows, tau, len(E)

def sat(n, rows, s, solver='cadical153'):
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    cl = []
    R = len(rows)
    val = {}  # wire -> list of literal per row (inputs constant)
    T = nv(); F = -T; cl.append([T])
    for w in range(n):
        val[w] = [T if (m >> w & 1) else F for m, _ in rows]
    for g in range(s):
        w = n + g
        t = nv()  # true = AND
        L = {a: nv() for a in range(w)}
        Rr = {b: nv() for b in range(w)}
        # exactly one each
        cl.append(list(L.values())); cl.append(list(Rr.values()))
        for a, b in itertools.combinations(range(w), 2):
            cl.append([-L[a], -L[b]]); cl.append([-Rr[a], -Rr[b]])
        # left < right
        for a in range(w):
            for b in range(a + 1):
                cl.append([-L[a], -Rr[b]])
        vs = []
        for r in range(R):
            lv, rv, v = nv(), nv(), nv()
            for a in range(w):
                x = val[a][r]
                cl.append([-L[a], -x, lv]); cl.append([-L[a], x, -lv])
                cl.append([-Rr[a], -x, rv]); cl.append([-Rr[a], x, -rv])
            # AND
            cl.append([-t, -v, lv]); cl.append([-t, -v, rv]); cl.append([-t, v, -lv, -rv])
            # OR
            cl.append([t, v, -lv]); cl.append([t, v, -rv]); cl.append([t, -v, lv, rv])
            vs.append(v)
        val[w] = vs
    out = val[n + s - 1]
    for r, (m, want) in enumerate(rows):
        cl.append([out[r]] if want else [-out[r]])
    with Solver(name=solver, bootstrap_with=cl) as S:
        return S.solve()

def minsize(np_, nl, edges, lo=None, hi=None):
    n, rows, tau, e = analyze(np_, nl, edges)
    target = e + tau - 1
    res = {}
    for s in range(max(n - 1, 1), target):
        t0 = time.time(); ok = sat(n, rows, s)
        print('  size', s, 'SAT' if ok else 'unsat', '%.1fs' % (time.time() - t0), flush=True)
        if ok:
            return n, e, tau, target, s
    return n, e, tau, target, target

if __name__ == '__main__':
    pass
