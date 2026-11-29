from load import *
from itertools import combinations
from collections import defaultdict
N=128
R=[sum(M[u]) for u in range(N)]; C=[sum(M[u][v] for u in range(N)) for v in range(N)]
tot=sum(R)
E=[[R[u]*C[v]/tot for v in range(N)] for u in range(N)]
res=[]
masks=[sum(1<<i for i in c) for r in (1,2,3) for c in combinations(range(7),r)]
for mu in masks:
  for mv in masks:
    cnt=defaultdict(lambda:[0,0])
    for u in range(N):
      for v in range(N):
        c=cnt[(u&mu,v&mv)]; c[0]+=E[u][v]; c[1]+=M[u][v]
    chi=sum((c[1]-c[0])**2/c[0] for c in cnt.values())
    df=len(cnt)
    res.append(((chi-df)/(2*df)**.5,mu,mv,df))
res.sort(reverse=True)
for r in res[:15]: print(r)
# also xor/sum functions of masked bits
