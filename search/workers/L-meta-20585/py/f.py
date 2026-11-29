from load import *
pc=lambda x:bin(x).count('1')
N=128
cols=[sum(M[u][v]<<u for u in range(128)) for v in range(128)]
import math
for name,R in (('cols',cols),('rows',rows)):
  z=[]
  for a in range(N):
    for b in range(a+1,N):
      e=pc(R[a])*pc(R[b])/N
      o=pc(R[a]&R[b])
      z.append(((o-e)/math.sqrt(e+1e-9),a,b,o,round(e,1)))
  z.sort()
  print(name,'top',z[-10:])
  print(name,'bottom',z[:5])
  zs=[t[0] for t in z]
  m=sum(zs)/len(zs); s=math.sqrt(sum((x-m)**2 for x in zs)/len(zs))
  print('mean',m,'sd',s)
