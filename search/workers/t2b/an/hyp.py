from parse import *
import sys
for fn in sys.argv[1:]:
    d=load(fn)
    N=d['NN']; raw=[d['bigNat_%d'%i] for i in range(3,9)]; TG=d['bigNat_9']; AA=d['bigNat_0'];HX=d['bigNat_1'];HY=d['bigNat_2']
    T=TG & (2**64-1); f=lambda x: T>>x&1
    asg=lambda p: sum(((raw[i]>>p)&1)<<i for i in range(6))
    mins=[x for x in range(64) if f(x) and all(not f(x&~(1<<i)) for i in range(6) if x>>i&1)]
    maxs=[y for y in range(64) if not f(y) and all(f(y|(1<<i)) for i in range(6) if not y>>i&1)]
    A=[i for i in range(N) if AA>>i&1]
    P=set((asg(i),asg(N+i)) for i in A)
    H=set((x,y) for x in mins for y in maxs+[0]) | set((x,x&~(1<<i)) for x in range(64) for i in range(6) if x>>i&1 and f(x) and not f(x&~(1<<i)))
    print(fn, N, len(P), len(H), P==H, sorted(P-H)[:10], sorted(H-P)[:10])
    seps=[i for i in range(64,N) if not AA>>i&1]
    print(' sep asg', set((asg(i),asg(N+i)) for i in seps))
