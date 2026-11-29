import random,subprocess,sys
from verify import cyl
random.seed(int(sys.argv[1])); K=int(sys.argv[2])
bad=0
for it in range(int(sys.argv[3])):
    vals=[]
    for g in range(K):
        pool=vals+[cyl('R',random.getrandbits(5)),cyl('C',random.getrandbits(5))]
        if g==0: x,y=pool
        else:
            x=vals[-1]; y=random.choice(pool+vals)
        vals.append(x&y if random.random()<.5 else x|y)
    T=vals[-1]
    o=subprocess.run(['./srch',str(T),str(K)],capture_output=True,text=True).stdout
    if 'CYL' in o: continue
    print(o.split('FOUND ')[1].split()[0] if 'FOUND' in o else 'X',end=' ')
    if 'FOUND' not in o: bad+=1; print('MISS',T); continue
    lines=o.splitlines()
    import verify
    v=verify.run(lines)
    if v[-1]!=T: bad+=1; print('WRONG',T)
print('bad',bad)
