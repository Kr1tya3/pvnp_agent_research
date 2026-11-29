from load import *
import itertools
N=128
# check row containment
cnt=0
for a in range(N):
  for b in range(N):
    if a!=b and rows[a]&rows[b]==rows[b]: cnt+=1
print('row containments',cnt)
cols=[sum(M[u][v]<<u for u in range(128)) for v in range(128)]
cnt=0
for a in range(N):
  for b in range(N):
    if a!=b and cols[a]&cols[b]==cols[b]: cnt+=1
print('col containments',cnt)
# symmetric?
print('sym', sum(M[u][v]==M[v][u] for u in range(N) for v in range(N)))
# dependence on u^v, u+v, u-v
from collections import Counter,defaultdict
for name,f in [('xor',lambda u,v:u^v),('sum',lambda u,v:(u+v)%N),('diff',lambda u,v:(u-v)%N),('and',lambda u,v:u&v)]:
  d=defaultdict(Counter)
  for u in range(N):
    for v in range(N): d[f(u,v)][M[u][v]]+=1
  pure=sum(max(c.values()) for c in d.values())
  print(name,pure)
# densities by bits of u, v
for b in range(7):
  print(b,[sum(M[u][v] for u in range(N) for v in range(N) if (u>>b)&1==x) for x in (0,1)],[sum(M[u][v] for u in range(N) for v in range(N) if (v>>b)&1==x) for x in (0,1)])
