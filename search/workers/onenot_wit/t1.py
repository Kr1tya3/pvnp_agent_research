import sys, time; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot'); sys.setrecursionlimit(1000000)
import kwit
E=[(0,i) for i in range(1,8)]
for k in (5,6):
    t0=time.time(); print(k, kwit.search(E, tuple(range(8)), k, 60), round(time.time()-t0,1), flush=True)
