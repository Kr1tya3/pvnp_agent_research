import sys, sat2, json
M, lo, hi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for s in range(lo, hi + 1):
    r, dt = sat2.solve(M, s, sym=True)
    print(M, s, 'SAT' if r else 'UNSAT', f'{dt:.1f}s', json.dumps(r) if r else '', flush=True)
    if r: break
