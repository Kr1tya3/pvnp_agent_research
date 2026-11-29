import sys,time,itertools
from parse import load
from emu import Env
d=load(sys.argv[1])
E=Env(d['NN'],d['bigNat_0'],d['bigNat_1'],d['bigNat_2'],[d['bigNat_%d'%i] for i in range(3,9)],d['bigNat_9'],d['cut'])
rows=d['rows']; T=[]
for lev in [3,2,1]:
    R=rows[lev]; inc=dict(R)
    t0=time.time()
    allZ=[sum(1<<i for i in c) for c in itertools.combinations(range(12),lev)]
    res={}
    for Z in allZ:
        Q=E.pr(T,Z)
        if not E.pOk(Z,Q): res[Z]=None; continue
        L=0
        while L<15 and E.okE(Q,(Z,L+1)): L+=1
        res[Z]=L
    mism=[(Z,res[Z],inc.get(Z)) for Z in allZ if res[Z]!=inc.get(Z)]
    print('level',lev,'time',round(time.time()-t0,1),'n',len(R),'mismatch',mism[:20], len(mism))
    from collections import Counter
    print(' excluded L values', Counter(res[Z] for Z in allZ if Z not in inc))
    T=R+T
