import json, random, sys
from paar import paar
R=json.load(open('rows.json'))
rowset=[frozenset(v for v in range(32) if (R[u]>>v)&1) for u in range(32)]
def cost(rects, resid):
    Y=[B for A,B in rects]+[s for s in resid if s]
    X=[A for A,B in rects if len(A)>1]
    terms=len(rects)+sum(1 for u,s in enumerate(resid) if s)
    # residual row terms use x_u directly
    yc=paar([frozenset(s) for s in Y], random.Random(0))
    xc=paar([frozenset(a+32 for a in A) for A in X], random.Random(0)) if X else 0
    return yc+xc+terms+terms-1
def run(seed, minA, minB):
    rnd=random.Random(seed); resid=[set(s) for s in rowset]; rects=[]
    while True:
        best=None
        for _ in range(300):
            u=rnd.randrange(32); A={u}; B=set(resid[u])
            order=list(range(32)); rnd.shuffle(order)
            for w in order:
                if w in A: continue
                nb=B & resid[w]
                if len(nb)>=minB and (len(A)+1)*len(nb) > len(A)*len(B)*0.9: A.add(w); B=nb
            if len(A)>=minA and len(B)>=minB:
                gain=len(A)*len(B)-len(A)-len(B)
                if best is None or gain>best[0]: best=(gain,frozenset(A),frozenset(B))
        if not best or best[0]<=0: break
        _,A,B=best; rects.append((A,B))
        for u in A: resid[u]-=B
    return cost(rects,resid), rects, resid
res=[]
for seed in range(int(sys.argv[1])):
    for minA,minB in ((2,3),(2,4),(3,3),(2,5),(3,4)):
        c,rects,resid=run(seed,minA,minB); res.append((c,seed,minA,minB,len(rects)))
res.sort(); print(res[:5])
