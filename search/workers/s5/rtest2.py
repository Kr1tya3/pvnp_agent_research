import random,subprocess,sys
from verify import cyl, run
random.seed(int(sys.argv[1])); K=int(sys.argv[2]); N=int(sys.argv[3])
bad=0; hist={}
for it in range(N):
    vals=[]; unused=set()
    for g in range(K):
        R=cyl('R',random.choice([3,5,6,9,10,12,7,11,13,14,19,21,22,25,26,28]))
        C=cyl('C',random.choice([3,5,6,9,10,12,7,11,13,14,19,21,22,25,26,28]))
        cands=[]
        if unused: cands.append(vals[random.choice(sorted(unused))])
        else: cands.append(R)
        rest=[vals[i] for i in range(len(vals))]+[R,C]
        y=random.choice(rest)
        x=cands[0]
        if x==y: y=C if x!=C else R
        z=x&y if random.random()<.5 else x|y
        unused={i for i in unused if vals[i] is not x}
        vals.append(z); unused.add(g)
    T=vals[-1]
    o=subprocess.run(['./srch',str(T),str(K)],capture_output=True,text=True).stdout
    if 'CYL' in o: hist[0]=hist.get(0,0)+1; continue
    if 'FOUND' not in o: bad+=1; print('MISS',T); continue
    k=int(o.split('FOUND ')[1].split()[0]); hist[k]=hist.get(k,0)+1
    if run(o.splitlines())[-1]!=T: bad+=1; print('WRONG',T)
print('bad',bad,hist)
