"""Exact Python model of the Lean search in the Table-2 template (W = 256-bit, rows = 6 input vectors)."""
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
MASK = (1 << 256) - 1; LOW = (1 << 128) - 1
GOAL = LOW << 128; NGOAL = LOW
def sep(x): return ((x >> 128) ^ x) & LOW
def ops(a, b): return [a & b, a | b, a & (b ^ MASK), b & (a ^ MASK)]
def cuts(ws):
    v = 0
    for w in ws: v |= sep(w)
    return v
def singles(l):
    if not l: return []
    a, rest = l[0], l[1:]
    return [(a, rest)] + [(b, [a] + bs) for b, bs in singles(rest)]
def pairs(l):
    if not l: return []
    a, rest = l[0], l[1:]
    return [(a, b, bs) for b, bs in singles(rest)] + [(b, c, [a] + bs) for b, c, bs in pairs(rest)]
def canon(l): return tuple(sorted(l))
def isgoal(ws): return len(ws) == 1 and ws[0] in (GOAL, NGOAL)
def kids(extra, a, b, r, w):
    v = sep(w) | cuts(r); out = []
    if v == LOW: out.append((extra, canon([w] + r)))
    if extra != 0 and (v | sep(a)) == LOW: out.append((extra - 1, canon([w, a] + r)))
    if extra != 0 and (v | sep(b)) == LOW: out.append((extra - 1, canon([w, b] + r)))
    if extra >= 2 and (v | sep(a) | sep(b)) == LOW: out.append((extra - 2, canon([w, a, b] + r)))
    return out
@lru_cache(maxsize=None)
def children(c):
    e, ws = c; out = []
    for a, b, r in pairs(list(ws)):
        for w in ops(a, b): out += kids(e, a, b, list(r), w)
    return tuple(out)
@lru_cache(maxsize=None)
def opt(k, c):   # optimized k e ws  (True = some circuit found)
    if isgoal(c[1]): return True
    if k == 0: return False
    return any(opt(k - 1, d) for d in children(c))
@lru_cache(maxsize=None)
def tree(k, c):   # nodes visited by a full (rejecting) evaluation without memo
    if k == 0 or isgoal(c[1]): return 1
    return 1 + sum(tree(k - 1, d) for d in children(c))
def sublists(l):
    res = [[]]
    for x in l: res = res + [s + [x] for s in res]
    return res
def level0(n, inputs):
    return [(n + 1 - len(ws), canon(ws)) for ws in sublists_lean(inputs) if len(ws) <= n + 1 and cuts(ws) == LOW]
def sublists_lean(l):
    # Lean List.sublists order: sublists [a,b] = [[],[a],[b],[a,b]]
    res = [[]]
    for x in l: res = res + [s + [x] for s in res]
    return res
def level(L):
    S = {}
    for c in L:
        for d in children(c): S[d] = 1
    return list(S)
