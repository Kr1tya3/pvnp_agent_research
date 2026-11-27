import json, random, sys
from collections import Counter
R=json.load(open('rows.json'))
def sets_rows(): return [frozenset(v for v in range(32) if (R[u]>>v)&1) for u in range(32)]
def sets_cols(): return [frozenset(u for u in range(32) if (R[u]>>v)&1) for v in range(32)]
def paar(S, rnd=None):
    S=[set(s) for s in S]; nxt=32; gates=0
    while True:
        c=Counter()
        for s in S:
            l=sorted(s)
            for i in range(len(l)):
                for j in range(i+1,len(l)): c[(l[i],l[j])]+=1
        if not c: break
        best=max(c.values())
        if best<2: break
        cand=[p for p,k in c.items() if k==best]
        a,b=(rnd.choice(cand) if rnd else cand[0])
        for s in S:
            if a in s and b in s: s-= {a,b}; s.add(nxt)
        nxt+=1; gates+=1
    # remaining: each set needs len-1 ORs
    gates+=sum(len(s)-1 for s in S)
    return gates
for name,f in (('rows',sets_rows),('cols',sets_cols)):
    best=min(paar(f(), random.Random(seed)) for seed in range(int(sys.argv[1])))
    print(name,'ensemble ORs',best,'total',best+63)
