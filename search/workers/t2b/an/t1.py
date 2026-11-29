import sys,time
from parse import load
from emu import Env
d=load(sys.argv[1])
E=Env(d['NN'],d['bigNat_0'],d['bigNat_1'],d['bigNat_2'],[d['bigNat_%d'%i] for i in range(3,9)],d['bigNat_9'],d['cut'])
r3=d['rows'][3]; r2=d['rows'][2]; r1=d['rows'][1]
print(len(r1),len(r2),len(r3))
for e in r3[:int(sys.argv[2])]:
    t0=time.time(); ok=E.okE(E.pr([],e[0]),e); 
    # also test L+1 fails?
    ok2=E.okE(E.pr([],e[0]),(e[0],e[1]+1))
    print(e, ok, 'L+1:',ok2, round(time.time()-t0,2))
