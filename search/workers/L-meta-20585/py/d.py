from load import *
import random
pc=lambda x:bin(x).count('1')
N=128
cols=[sum(M[u][v]<<u for u in range(128)) for v in range(128)]
# random maximal rectangles via closure
best=[]
seen=set()
random.seed(1)
for t in range(20000):
    u=random.randrange(N); w=random.randrange(N)
    C=rows[u]&rows[w]
    if pc(C)<3: continue
    # closure
    R=(1<<N)-1
    for v in range(N):
        if C>>v&1: R&=cols[v]
    C2=(1<<N)-1
    for x in range(N):
        if R>>x&1: C2&=rows[x]
    key=(R,C2)
    if key in seen: continue
    seen.add(key)
    best.append((pc(R)*pc(C2),pc(R),pc(C2),R,C2))
best.sort(reverse=True)
for b in best[:30]: print(b[:3])
print(len(best))
