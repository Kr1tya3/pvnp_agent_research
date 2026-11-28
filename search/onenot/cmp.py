import sys,re; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot')
from parse import *; from enc import encode
fn=sys.argv[1]; d=bignats(fn); src=open(fn).read()
L=list(map(int,re.search(r'decide \(∃ i < \(\[([\d, ]+)\]',src).group(1).split(', ')))
n=int(re.search(r'Fin (\d+) → Bool',src).group(1))
E=[(L[2*i],L[2*i+1]) for i in range(len(L)//2)]
e=encode(n,E)
NN=int(re.search(r'def NN : Nat := (\d+)',src).group(1))
print('NN',NN,e['NN'])
for k,v in [('AA',0),('HX',1),('HY',2),('TG',11)]: print(k, d['bigNat_%d'%v]==e[k])
for i in range(n): print('P',i,d['bigNat_%d'%(3+i)]==e['P'][i], hex(d['bigNat_%d'%(3+i)]^e['P'][i])[:40])
def segs(name):
    s=re.search(r'def %s : List \(ℕ × ℕ\) := \[(.*)\]'%name,src).group(1)
    return [tuple(map(int,x)) for x in re.findall(r'\((\d+), (\d+)\)',s)]
print(segs('segsX')==e['segsX'], segs('segsY')==e['segsY'])
