import sys; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot')
from parse import *
import re
fn=sys.argv[1]
d=bignats(fn)
src=open(fn).read()
NN=int(re.search(r'def NN : Nat := (\d+)',src).group(1))
AA=d['bigNat_0'];HX=d['bigNat_1'];HY=d['bigNat_2'];P=[d['bigNat_%d'%i] for i in range(3,11)];TG=d['bigNat_11']
n=len(P)
def vec(b): return tuple((P[i]>>b)&1 for i in range(n))
pts=[vec(j) for j in range(64)]
print('NN',NN)
print('points', [''.join(map(str,v)) for v in pts])
print('TG pts', bin(TG&(2**64-1))[2:].zfill(64)[::-1])
pairs=[]
for i in range(NN):
    if AA>>i&1:
        pairs.append((i,vec(i),vec(NN+i),TG>>i&1,TG>>(NN+i)&1))
print(len(pairs))
for p in pairs[:40]: print(p[0],''.join(map(str,p[1])),''.join(map(str,p[2])),p[3],p[4])
print('HX bits',[i for i in range(NN) if HX>>i&1][:30])
print('HY bits',[i for i in range(NN) if HY>>i&1])
print('AA zero bits',[i for i in range(64,NN) if not AA>>i&1])
print('TG bits >= NN', [i-NN for i in range(NN,2*NN) if TG>>i&1][:10], TG.bit_length())
