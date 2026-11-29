from load import *
import random
pc=lambda x:bin(x).count('1')
N=128
S=[set(v for v in range(N) if r>>v&1) for r in rows]
def score(S):
  best=[]
  for a in range(len(S)):
    for b in range(len(S)):
      if a==b: continue
      for s in range(1,N):
        o1=len(S[a]&{(v+s)%N for v in S[b]})
        o2=len(S[a]&{v^s for v in S[b]})
        e=len(S[a])*len(S[b])/N
        best.append(((o1-e)/(e**.5+1e-9),'add',a,b,s))
        best.append(((o2-e)/(e**.5+1e-9),'xor',a,b,s))
  best.sort(reverse=True); return best[:8]
print(score(S[:40]))
