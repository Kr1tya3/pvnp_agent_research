import sys, random, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/table2')
import sim
from pairs import *
T = int(sys.argv[1]); n = int(sys.argv[2]); depth = int(sys.argv[3]); iters = int(sys.argv[4])
rnd = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 3)
E = edges(T); P = [p for p in pool(T) if p not in E]
def sc(ps):
    vs, _ = rows_of(ps)
    if len(set(vs)) < 6: return 10**12
    sim.children.cache_clear()
    L = sim.level0(n, vs); tot = 0
    for _ in range(depth):
        L = sim.level(L); tot += len(L)
    return tot
cur = E[:]; c = sc(cur); print('edges', c, flush=True)
cur = E + rnd.sample(P, 128 - len(E)); c = sc(cur); print('start', c, flush=True)
t = time.time()
for it in range(iters):
    new = cur[:]
    for _ in range(rnd.randint(1, 6)):
        new[rnd.randrange(len(E), 128)] = rnd.choice(P)
    v = sc(new)
    if v <= c: cur, c = new, v
    if it % 10 == 0: print(it, c, f'{time.time()-t:.0f}s', flush=True)
import json; json.dump(cur, open(f'runs/pairs_{T}_{n}.json', 'w'))
print('final', c)
