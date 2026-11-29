import sys, sat2
M, lo, hi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for which, X in (('pos', M), ('neg', ~M & 0xffff)):
    for s in range(lo, hi + 1):
        r, dt = sat2.solve(X, s, sym=True, single=True)
        print(M, which, s, 'SAT' if r else 'UNSAT', f'{dt:.1f}s', r[0] if r else '', flush=True)
        if r: break
