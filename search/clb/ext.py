#!/usr/bin/env python3
"""ext.py M k [N] : for A in (M, ~M): enumerate up to N minimum single-output circuits for A (sizes from single_M.log
or searched), fix them as the first gates, and ask for the rest (k - sA gates) to finish the other graph."""
import sys, json, time, sat2
def minsize(X, k):
    for s in range(1, k + 1):
        r, _ = sat2.solve(X, s, sym=True, single=True)
        if r: return s
def search(M, k, N=200, order=('pos', 'neg')):
  NM = ~M & 0xffff
  for first, X in [(f, M if f == 'pos' else NM) for f in order]:
    sA = minsize(X, k)
    for sa in (sA, sA + 1):
        if sa >= k: continue
        circs, _ = sat2.solve(X, sa, sym=True, single=True, enum=N)
        print(first, 'size', sa, 'circuits', len(circs), flush=True)
        for C0, _, _ in circs:
            def extra(sel, isand, o1, o2, n, C0=C0):
                cl = []
                for g, (o, ins) in enumerate(C0):
                    cl += [[sel(g, 0, ins[0])], [sel(g, 1, ins[1])], [isand(g)] if o == 'and' else [-isand(g)]]
                return cl
            r, dt = sat2.solve(M, k, sym=False, extra=extra)
            if r:
                sat2.verify(M, *r)
                print('FOUND', json.dumps(r), flush=True); return r
  print('none', flush=True)

if __name__ == '__main__':
    search(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 200)


def union(M, k):
    """two separate minimum circuits, the second renumbered after the first; None if their sizes exceed k"""
    NM = ~M & 0xffff
    sa = minsize(M, k); sb = minsize(NM, k)
    if sa is None or sb is None or sa + sb > k: return None
    A, _ = sat2.solve(M, sa, sym=True, single=True); B, _ = sat2.solve(NM, sb, sym=True, single=True)
    n = 8
    shift = lambda w: w if w < n else w + sa
    C = A[0] + [(o, [shift(i) for i in ins]) for o, ins in B[0]]
    r = (C, n + sa - 1, n + sa + sb - 1)
    sat2.verify(M, *r)
    return r
