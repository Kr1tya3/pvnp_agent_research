from load import *
import random
pc=lambda x:bin(x).count('1')
N=128
cols=[sum(M[u][v]<<u for u in range(128)) for v in range(128)]
def best_k(rowsets,k,iters=3000):
    best=0;bb=None
    for t in range(iters):
        # greedy: start random row, add rows maximizing intersection
        S=[random.randrange(N)]; C=rowsets[S[0]]
        while len(S)<k:
            cand=max((pc(C&rowsets[w]),w) for w in range(N) if w not in S)
            S.append(cand[1]); C&=rowsets[cand[1]]
        if pc(C)>best: best=pc(C);bb=(S,C)
    return best,bb
random.seed(0)
# shuffled control: random matrix with same row weights
def control():
    rs=[]
    for r in rows:
        w=pc(r); s=random.sample(range(N),w); rs.append(sum(1<<i for i in s))
    return rs
ctl=control()
for k in (2,3,4,5,6,8):
    print(k,best_k(rows,k,500)[0],best_k(ctl,k,500)[0])
