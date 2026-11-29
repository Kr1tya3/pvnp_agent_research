from load import *
from math import log2
N=128
R=[sum(M[u]) for u in range(N)]; C=[sum(M[u][v] for u in range(N)) for v in range(N)]
tot=sum(R)
H=lambda p: 0 if p<=0 or p>=1 else -p*log2(p)-(1-p)*log2(1-p)
print('uniform',N*N*H(tot/N/N))
print('row',sum(N*H(r/N) for r in R))
# iterative proportional fitting logistic-ish: p=1-(1-a_u)(1-b_v)? just use rank-1 product clipped
print('rank1',sum(H(min(.999,R[u]*C[v]/tot)) for u in range(N) for v in range(N)))
