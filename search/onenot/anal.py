import sys,re; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot')
from parse import *
fn=sys.argv[1]
d=bignats(fn); src=open(fn).read()
NN=int(re.search(r'def NN : Nat := (\d+)',src).group(1))
AA=d['bigNat_0'];P=[d['bigNat_%d'%i] for i in range(3,11)];TG=d['bigNat_11']
L=list(map(int,re.search(r'decide \(∃ i < \(\[([\d, ]+)\]',src).group(1).split(', ')))
E=[(L[2*i],L[2*i+1]) for i in range(len(L)//2)]
n=8
def f(x): return any(x>>a&1 and x>>b&1 for a,b in E)
def S(x): return ''.join(str(x>>i&1) for i in range(n))
def vec(b): return sum(((P[i]>>b)&1)<<i for i in range(n))
pts=[vec(j) for j in range(64)]
def segs(name):
    s=re.search(r'def %s : List \(ℕ × ℕ\) := \[(.*)\]'%name,src).group(1)
    return [tuple(map(int,x)) for x in re.findall(r'\((\d+), (\d+)\)',s)]
sx=segs('segsX'); sy=segs('segsY')
X=[vec(a+1) for a,b in sx]
ind=[y for y in range(256) if not f(y)]
mis=[y for y in ind if all(f(y|1<<i) for i in range(n) if not y>>i&1)]
print('E',E)
print('MIS',[S(y) for y in mis])
pc=lambda x: bin(x).count('1')
bd=[x for x in range(256) if f(x) and any(not f(x&~(1<<i)) for i in range(n) if x>>i&1)]
print('#bd',len(bd),'#X',len(X),set(X)<=set(bd), [S(x) for x in bd if x not in X])
print('pts in X', sum(p in X for p in pts), 'pts weights', [pc(p) for p in pts])
edges=[ (1<<a)|(1<<b) for a,b in E]
print('X - pts', [S(x) for x in X if x not in pts], 'pts - X',[S(p) for p in pts if p not in X])
print('pts edges?', sum(p in edges for p in pts))
print('order X', [S(x) for x in X][:20])
print('pts sorted?', pts==sorted(pts), pts[:5], pts[-3:])
nonedge=[x for x in range(256) if f(x) and x not in edges]
print('first64 nonedge true?', nonedge[:64]==pts)
Y=[vec(NN+a+1) for a,b in sy]
print('Y', Y)
bdf=[y for y in range(256) if not f(y) and any(f(y|1<<i) for i in range(n) if not y>>i&1)]
print('#bdf',len(bdf))
for a,b in sy:
    y=vec(NN+a+1); xs=[vec(i) for i in range(a+1,b)]
    up=[y|1<<i for i in range(n) if not y>>i&1 and f(y|1<<i)]
    print(S(y), len(xs), sorted(xs)==xs, set(up)<=set(xs), [S(x) for x in xs if x not in up and x not in edges], y in mis)
