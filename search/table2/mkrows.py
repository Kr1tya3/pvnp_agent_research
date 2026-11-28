import json, sys
T = int(sys.argv[1]); f = lambda r: (T >> r) & 1
mins = [r for r in range(64) if f(r) and not any(f(r & ~(1 << i)) for i in range(6) if (r >> i) & 1)]
maxs = [r for r in range(64) if not f(r) and all(f(r | (1 << i)) for i in range(6) if not (r >> i) & 1)]
json.dump({'n': 6, 'rows': [[r, 1] for r in mins] + [[r, 0] for r in maxs], 'ops': 'mon'}, open(sys.argv[2], 'w'))
print(len(mins), len(maxs))
