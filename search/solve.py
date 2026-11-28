#!/usr/bin/env python3
"""solve.py a b c [gates] [maxnot] [n_thermo] [len] : find gates (AND/OR/NOT, fan-in two, <= maxnot NOTs) over the
thermometer inputs x_i = (i < t) for i < n_thermo, plus the constants false and true, whose wires carry bits t of a, b, c
for t < len. Prints JSON {gates, p, q, r} or UNSAT."""
import sys, json
a, b, c = map(int, sys.argv[1:4]); G = int(sys.argv[4]) if len(sys.argv) > 4 else 5
MN = int(sys.argv[5]) if len(sys.argv) > 5 else 2; NT = int(sys.argv[6]) if len(sys.argv) > 6 else 4; L = int(sys.argv[7]) if len(sys.argv) > 7 else 5
M = (1 << L) - 1
pat = lambda f: sum(1 << t for t in range(L) if f(t))
X = [pat(lambda t, i=i: i < t) for i in range(NT)] + [0, M]
T = [pat(lambda t, v=v: (v >> t) & 1) for v in (a, b, c)]
best = None
def dfs(w, gates, nots):
    global best
    have = sum(1 for x in set(T) if x in w)
    if have == len(set(T)): best = (list(w), list(gates)); return True
    if len(set(T)) - have > G - len(gates): return False
    n = len(w)
    for i in range(n):
        if nots < MN:
            v = (~w[i]) & M
            if v not in w and dfs(w + [v], gates + [('not', [i])], nots + 1): return True
        for j in range(i + 1, n):
            for op, v in (('and', w[i] & w[j]), ('or', w[i] | w[j])):
                if v not in w and dfs(w + [v], gates + [(op, [i, j])], nots): return True
    return False
if dfs(X, [], 0):
    w, g = best
    print(json.dumps({'gates': g, 'p': w.index(T[0]), 'q': w.index(T[1]), 'r': w.index(T[2])}))
else: print('UNSAT')
