import sys, functools
FULL = (1 << 64) - 1
X = [sum(1 << r for r in range(64) if (r >> i) & 1) for i in range(6)]
def cof(f, i, b):
    g = 0
    for r in range(64):
        rr = (r | (1 << i)) if b else (r & ~(1 << i))
        if (f >> rr) & 1: g |= 1 << r
    return g
@functools.lru_cache(None)
def best(f):   # (cost, expr) tree cost
    if f in (0, FULL): return (0, ('c', f))
    if f in X: return (0, ('x', X.index(f)))
    res = (99, None)
    for i in range(6):
        f0, f1 = cof(f, i, 0), cof(f, i, 1)
        if f0 == f1: continue
        c0, e0 = best(f0); c1, e1 = best(f1)
        if f0 == 0: cand = (c1 + 1, ('and', ('x', i), e1))
        elif f1 == FULL: cand = (c0 + 1, ('or', ('x', i), e0))
        else: cand = (c0 + c1 + 2, ('or', e0, ('and', ('x', i), e1)))
        res = min(res, cand, key=lambda t: t[0])
    return res
def dag(e, memo, gates):
    if e[0] == 'x': return e[1]
    if e[0] == 'c': raise Exception('const')
    a = dag(e[1], memo, gates); b = dag(e[2], memo, gates)
    key = (e[0], min(a, b), max(a, b))
    if key not in memo: gates.append((e[0], [a, b])); memo[key] = 6 + len(gates) - 1
    return memo[key]
for T in map(int, sys.argv[1:]):
    c, e = best(T); memo = {}; gates = []; dag(e, memo, gates)
    print(T, 'tree', c, 'dag', len(gates))
