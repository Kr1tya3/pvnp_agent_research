import sys, random, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/table2')
from pairs import *
T = int(sys.argv[1]); n = int(sys.argv[2]); iters = int(sys.argv[3])
random.seed(1)
E = edges(T); P = [p for p in pool(T) if p not in E]
def sc(r): return 10**12 if not isinstance(r, tuple) else sum(r[1])
best = E[:]; b = cost(T, n, best); print('edges', b, flush=True)
# try adding pairs greedily from random samples
for it in range(iters):
    cand = best + random.sample(P, 128 - len(best)) if len(best) < 128 else best
    r = cost(T, n, cand)
    print(it, sc(r), r[1] if isinstance(r, tuple) else r, flush=True)
