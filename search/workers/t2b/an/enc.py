from parse import *
import sys
d=load(sys.argv[1])
N=d['NN']; raw=[d['bigNat_%d'%i] for i in range(3,9)]; TG=d['bigNat_9']; AA=d['bigNat_0'];HX=d['bigNat_1'];HY=d['bigNat_2']
T=TG & (2**64-1)
f=lambda x: T>>x&1
def asg(p): return sum(((raw[i]>>p)&1)<<i for i in range(6))
mins=[x for x in range(64) if f(x) and all(not f(x&~(1<<i)) for i in range(6) if x>>i&1)]
maxs=[y for y in range(64) if not f(y) and all(f(y|(1<<i)) for i in range(6) if not y>>i&1)]
print('mins',mins); print('maxs',maxs)
A=[i for i in range(N) if AA>>i&1]
pairs=[(asg(i),asg(N+i)) for i in A]
print('npairs',len(pairs), 'distinct',len(set(pairs)))
print('all x in mins', all(x in mins for x,y in pairs), 'all y in maxs', all(y in maxs for x,y in pairs))
allp=[(x,y) for x in mins for y in maxs]
print('mins*maxs', len(allp), 'covered', len(set(pairs)&set(allp)))
for (a,b) in d['segsX']+d['segsY']:
    xs=sorted(set(asg(i) for i in range(a+1,b))); ys=sorted(set(asg(N+i) for i in range(a+1,b)))
    print((a,b), 'x',xs if len(xs)<4 else len(xs), 'y', ys if len(ys)<4 else len(ys), 'sepbits', [AA>>a&1, HX>>a&1, HY>>a&1])
# positions not in A in [64,N)
print('nonA', [i for i in range(64,N) if not AA>>i&1])
print('TG on A', all(TG>>i&1 and not TG>>(N+i)&1 for i in A))
print('top bits', [ (i,asg(i)) for i in range(N, N+64) if True][:3])
seps=[i for i in range(64,N) if not AA>>i&1]
print('sep asg', [(asg(i),asg(N+i)) for i in seps])
print('hi low64', [asg(N+i) for i in range(64)])
print('TG hi', [TG>>(N+i)&1 for i in seps], 'TG sep', [TG>>i&1 for i in seps])
print('TG hi low', [TG>>(N+i)&1 for i in range(64)])
print('maxbit', max(r.bit_length() for r in raw), 2*N)
# ordering within segments
for (a,b) in d['segsX'][:4]+d['segsY'][:4]:
    print([(asg(i),asg(N+i)) for i in range(a+1,b)])
