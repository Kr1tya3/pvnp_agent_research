import sys, random, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/table2')
from pairs import *
T = int(sys.argv[1]); n = int(sys.argv[2]); iters = int(sys.argv[3])
rnd = random.Random(2)
E = edges(T); P = [p for p in pool(T) if p not in E]
def sc(ps):
    r = cost(T, n, ps, cap=10**6)
    return 10**12 if not isinstance(r, tuple) else sum(r[1])
cur = E + rnd.sample(P, 128 - len(E)); c = sc(cur); print('start', c, flush=True)
for it in range(iters):
    new = cur[:]
    for _ in range(rnd.randint(1, 4)):
        i = rnd.randrange(len(E), 128); new[i] = rnd.choice(P)
    v = sc(new)
    if v <= c: cur, c = new, v
    if it % 20 == 0: print(it, c, flush=True)
print('final', c, cost(T, n, cur)[1])
