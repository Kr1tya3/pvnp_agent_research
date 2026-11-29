from load import *
pc=lambda x:bin(x).count('1')
N=128
cols=[sum(M[u][v]<<u for u in range(128)) for v in range(128)]
for name,R in (('rows',rows),('cols',cols)):
  print(name)
  for a in range(N):
    for b in range(N):
      if a!=b and R[a]&R[b]==R[b]: print(' sub',b,'<',a,pc(R[b]),pc(R[a]))
  # union of two
  cnt=0
  for a in range(N):
    sub=[b for b in range(N) if b!=a and R[b]&R[a]==R[b]]
    ok=False
    U=0
    for b in sub: U|=R[b]
    if U==R[a]: cnt+=1
  print('rows that are union of their subsets',cnt)
  ds=sorted(pc(R[a]^R[b]) for a in range(N) for b in range(a+1,N))
  print('min ham',ds[:20])
