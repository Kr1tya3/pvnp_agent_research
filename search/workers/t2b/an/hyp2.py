from parse import *
import sys,re
for fn in sys.argv[1:]:
    d=load(fn)
    N=d['NN']; raw=[d['bigNat_%d'%i] for i in range(3,9)]; TG=d['bigNat_9']; AA=d['bigNat_0']
    asg=lambda p: sum(((raw[i]>>p)&1)<<i for i in range(6))
    A=[i for i in range(N) if AA>>i&1]
    ok=True
    for j,c in enumerate(d['cut']):
        v,lit=(j%6, 1 if j<6 else 0)
        for p in range(64):
            if (c>>p&1) != ((p>>v&1)==lit): ok=False;print('low',j,p)
        for i in A:
            x,y=asg(i),asg(N+i)
            exp = ((x>>v&1)==lit) or ((y>>v&1)==lit)
            if (c>>i&1)!=exp: ok=False
        nonA=[i for i in range(64,N) if not AA>>i&1 and c>>i&1]
        hi = c>>N
    print(fn, ok, len(d['cut']), re.search(r'def exclusions : List ℕ := (.*)',d['txt']).group(1)[:50], re.search(r'def six : (.*)',d['txt']).group(1)[:80])
