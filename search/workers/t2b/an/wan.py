import re,glob,sys
sys.path.insert(0,'/home/ubuntu/pnp_hard/search/table2')
from t2b_wit import sim, cof, XV
F=(1<<64)-1
cnt={}
for fn in glob.glob('/home/ubuntu/pnp_hard/search/workers/t2b/wits/*.w'):
    l=open(fn).read().split('\n')
    c=[(o,(int(a),int(b))) for o,a,b in re.findall(r'⟨\.(\w+), \[(\d+), (\d+)\]⟩',l[0])]
    T=None
    T=sim(c)[-1]
    w=sim(c); assert w[-1]==T, fn
    S=set(w)
    form=[]
    for i in range(6):
        f0,f1=cof(T,i,0),cof(T,i,1)
        if f0 in S and f1 in S: form.append(('both',i))
    # top gate children
    o,(a,b)=c[-1]; ch=(w[a],w[b])
    top=o+':'+','.join('x' if v in XV else 'g' for v in ch)
    k=('shannon' if form else 'no', top)
    cnt[k]=cnt.get(k,0)+1
print(cnt)
