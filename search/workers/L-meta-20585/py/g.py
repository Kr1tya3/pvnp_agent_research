from load import *
from itertools import combinations
N=128
res=[]
masks=[sum(1<<i for i in c) for r in (1,2,3) for c in combinations(range(7),r)]
tot=sum(map(sum,M)); p=tot/N/N
for mu in [0]+masks:
  for mv in [0]+masks:
    if mu==0 and mv==0: continue
    from collections import defaultdict
    cnt=defaultdict(lambda:[0,0])
    for u in range(N):
      for v in range(N):
        c=cnt[(u&mu,v&mv)]; c[0]+=1; c[1]+=M[u][v]
    chi=sum((c[1]-c[0]*p)**2/(c[0]*p*(1-p)) for c in cnt.values())
    df=len(cnt)-1
    res.append(((chi-df)/(2*df)**.5,mu,mv,df))
res.sort(reverse=True)
for r in res[:15]: print(r)
