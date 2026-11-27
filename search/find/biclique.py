import sys, itertools
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
M = int(sys.argv[1]); n = int(sys.argv[2])
A = [[(M >> (n * u + v)) & 1 for v in range(n)] for u in range(n)]
E = [(u, v) for u in range(n) for v in range(n) if A[u][v]]
# candidate bicliques: every row set R (nonempty) with C = all common neighbours, plus every column set C with all common rows
cands = set()
for k in range(1, n + 1):
    for R in itertools.combinations(range(n), k):
        C = tuple(v for v in range(n) if all(A[u][v] for u in R))
        if C: cands.add((R, C))
    for C in itertools.combinations(range(n), k):
        R = tuple(u for u in range(n) if all(A[u][v] for v in C))
        if R: cands.add((R, C))
cands = list(cands)
w = WCNF()
for e in E:
    w.append([i + 1 for i, (R, C) in enumerate(cands) if e[0] in R and e[1] in C])
for i, (R, C) in enumerate(cands): w.append([-(i + 1)], weight=len(R) + len(C))
with RC2(w) as s:
    m = s.compute(); chosen = [cands[i - 1] for i in m if i > 0]
cost = sum(len(R) + len(C) for R, C in chosen) - 1
print('gates', cost, chosen)
