import sys,re; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot')
from parse import *
fn=sys.argv[1]
d=bignats(fn); src=open(fn).read()
NN=int(re.search(r'def NN : Nat := (\d+)',src).group(1))
AA=d['bigNat_0'];P=[d['bigNat_%d'%i] for i in range(3,11)];TG=d['bigNat_11']
def segs(name):
    s=re.search(r'def %s : List \(ℕ × ℕ\) := \[(.*)\]'%name,src).group(1)
    return [tuple(map(int,x)) for x in re.findall(r'\((\d+), (\d+)\)',s)]
n=8
def S(b): return ''.join(str((P[i]>>b)&1) for i in range(n))
sx=segs('segsX'); sy=segs('segsY')
print('segX', len(sx), 'segY', len(sy))
for a,b in sx: print('X', S(a+1), [S(NN+i) for i in range(a+1,b)])
for a,b in sy: print('Y', S(NN+a+1), [S(i) for i in range(a+1,b)])
print('first',sx[0], 'gap', sx[-1], sy[0])
