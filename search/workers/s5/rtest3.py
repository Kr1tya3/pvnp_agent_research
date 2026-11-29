import random,subprocess
from verify import cyl, run
random.seed(11); bad=0; hist={}
R=lambda: cyl('R',random.getrandbits(5)); C=lambda: cyl('C',random.getrandbits(5))
for it in range(60):
    t=it%4
    if t==0: T=((R()&C())|(R()&C())|(R()&C()))&(R()|C()); K=6
    elif t==1: a=R()|C(); T=((a&R())|C())&(a|R()) ; K=5
    elif t==2: T=(((R()&C())|R())&C()|(R()&C()))|(R()&C()); K=7
    else: a=R()&C(); b=a|(R()&C()); T=(b&(R()|C()))|(a&C())|((R()|C())&R()) ; K=8
    o=subprocess.run(['./srch',str(T),str(min(K,7))],capture_output=True,text=True).stdout
    if 'CYL' in o: continue
    if 'FOUND' not in o:
        if K<=7: bad+=1; print('MISS',T,K)
        continue
    k=int(o.split('FOUND ')[1].split()[0]); hist[(t,k)]=hist.get((t,k),0)+1
    if run(o.splitlines())[-1]!=T: bad+=1; print('WRONG',T)
print(bad,sorted(hist.items()))
