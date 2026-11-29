import re,glob,sys,itertools
sys.path.insert(0,'/home/ubuntu/pnp_hard/search/table2')
from t2b_wit import sim
def perm(T,p):
    r=0
    for x in range(64):
        if T>>x&1:
            y=sum(((x>>i)&1)<<p[i] for i in range(6)); r|=1<<y
    return r
def dual(T): return sum(1<<x for x in range(64) if not (T>>(63-x))&1)
known={}
for fn in glob.glob('/home/ubuntu/pnp_hard/search/workers/t2b/wits/*.w'):
    c=[(o,(int(a),int(b))) for o,a,b in re.findall(r'⟨\.(\w+), \[(\d+), (\d+)\]⟩',open(fn).read())]
    known[sim(c)[-1]]=fn
for T in map(int,sys.argv[1:]):
    hit=None
    for p in itertools.permutations(range(6)):
        for d in (0,1):
            U=perm(dual(T) if d else T,p)
            if U in known: hit=(known[U],p,d)
    print(T,hit)
