import itertools
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
T=[3,6,12,24,17,33,66,132,264,528,160,640,576,320,288]
F=[50,69,104,116,138,201,208,276,385,402,521,548,554,770,773]
bits=lambda x:[i for i in range(10) if x>>i&1]
E=[tuple(bits(t)) for t in T]; Fs=[set(bits(f)) for f in F]
subs=[frozenset(c) for k in range(1,6) for c in itertools.combinations(range(10),k)]
rects=[]
for A in subs:
    for B in subs:
        if min(A)>min(B) or A&B: continue
        if any(f&A and f&B for f in Fs): continue
        cov=frozenset(i for i,(u,v) in enumerate(E) if (u in A and v in B) or (v in A and u in B))
        if cov: rects.append((A,B,cov))
# keep only maximal-coverage-per-cost dominance roughly: dedupe by (cov, cost)
best={}
for A,B,c in rects:
    cost=len(A)+len(B)-1
    k=c
    if k not in best or best[k][0]>cost: best[k]=(cost,A,B)
R=[(v[0],v[1],v[2],k) for k,v in best.items()]
print('valid rects',len(rects),'distinct coverage',len(R))
w=WCNF()
x=[i+1 for i in range(len(R))]
for e in range(15): w.append([x[i] for i,r in enumerate(R) if e in r[3]])
for i,r in enumerate(R): w.append([-x[i]], weight=r[0]+1)   # each rectangle: its gates + one OR to join (total = sum - 1)
with RC2(w) as rc:
    m=rc.compute(); cost=rc.cost
sel=[R[i] for i in range(len(R)) if m[i]>0]
print('min two-level cost', cost-1, 'rects', len(sel))
for c,A,B,k in sel: print(sorted(A),sorted(B),c)
