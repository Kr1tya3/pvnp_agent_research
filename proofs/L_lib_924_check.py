import itertools, random
from math import factorial
def fib(n):
    a, b = 0, 1
    for _ in range(n): a, b = b, a + b
    return a
def matchings(edges):
    edges = list(edges); out = []
    for k in range(len(edges) + 1):
        for S in itertools.combinations(edges, k):
            vs = [x for e in S for x in e]
            if len(vs) == len(set(vs)): out.append(frozenset(S))
    return out
def check(v, L, E):
    lift = lambda e: (e[0] * (L + 1), e[1] * (L + 1))
    rails = {(z1 * (L + 1) + z2, z1 * (L + 1) + z2 + 1) for z1 in range(v) for z2 in range(L)}
    old = matchings(E); big = matchings({lift(e) for e in E} | rails)
    ft, wp, d = fib(L + 1), fib(L + 2), v // 2
    for S in old:
        cnt = sum(1 for T in big if frozenset(e for e in E if lift(e) in T) == S)
        if cnt != ft ** (2 * len(S)) * wp ** (v - 2 * len(S)): return 'part1 fails', S
    m = lambda r: sum(1 for S in old if len(S) == r)
    if len(big) != sum(m(r) * ft ** (2 * r) * wp ** (v - 2 * r) for r in range(d + 1)): return 'part2 fails'
    if L % 2 == 0 and factorial(v) < wp:
        if ft ** 2 % wp != 1: return 'cassini fails'
        q = [len(big) // wp ** (v % 2)]
        for ri in range(d):   # Nat.rec: q (ri+1) = f ri (q ri)
            z = q[-1]; q.append(max(0, z - (z % wp) * ft ** (2 * (d - ri))) // wp ** 2)
        for off in range(d + 1):
            if q[off] % wp != m(d - off): return 'part3 fails', off, q, [m(r) for r in range(d + 1)]
    return 'ok'
random.seed(1); bad = 0; n = 0
for v in range(1, 6):
    for L in range(0, 7):
        for t in range(6):
            pairs = [(a, b) for a in range(v) for b in range(a + 1, v)]
            E = [p for p in pairs if random.random() < 0.6]
            if len({x for e in E for x in e} | set()) > 12 or len(E) + v * L > 16: continue
            r = check(v, L, E); n += 1
            if r != 'ok': bad += 1; print(v, L, E, r)
print('cases', n, 'bad', bad)
