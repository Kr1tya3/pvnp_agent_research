import numpy as np, random, sys
def run(r,q,s,d,seed):
    rng=random.Random(seed)
    k=q*s; u=d-s; M=(1<<k)-1
    def rot(h,w):
        h%=k
        return ((w<<h)|(w>>(k-h)))&M
    def step(w):
        out=np.zeros_like(w)
        for i in range(k):
            b=((w>>i)&1) ^ ((1-((w>>((i+1)%k))&1)) & ((w>>((i+2)%k))&1))
            out|=b<<i
        return out
    def state(col,w,name,c):
        g=2 if col else 1
        x=rot(3 if col else 1,w)^name
        for j in range(r):
            x=step(x^rot(g,x)^rot(k-g,x))^rot(3*(j+1)+1 if col else 2*j,w)^c[j]
        return x
    reach=lambda col:7*r-2 if col else 5*r-3
    delay=lambda col:3*r+1 if col else 2*r-2
    nr,nc=rng.randrange(1<<k),rng.randrange(1<<k)
    cr=[rng.randrange(1<<k) for _ in range(r)]; cc=[rng.randrange(1<<k) for _ in range(r)]
    off=rng.randrange(k); bank=[rng.random()<0.5 for _ in range(q)]
    p=[(off+i*s)%k for i in range(q)]
    def sensor(i,w):
        st=state(bank[i],w,nc if bank[i] else nr, cc if bank[i] else cr)
        return (st>>((p[i]+delay(bank[i]))%k))&1
    valid=all(reach(b)<=d for b in bank)
    W=np.arange(1<<k,dtype=np.int64)
    S=[sensor(i,W) for i in range(q)]
    # K matrices
    U=1<<u
    Ks=[]
    for i in range(q):
        Kmat=np.zeros((U,U),dtype=object)
        zs=np.arange(1<<(s-1),dtype=np.int64)
        for b in range(U):
            base=(zs<<1)|(b<<(s+1))
            h0=sensor(i,rot(p[i],base)); h1=sensor(i,rot(p[i],base|(1<<s)))
            val=np.where(h0==h1,0,np.where(h0==1,-1,1))
            for z in range(1<<(s-1)):
                Kmat[z%U,b]+=int(val[z])
        Ks.append(Kmat)
    P=np.identity(U,dtype=object)
    for Km in Ks: P=P.dot(Km)
    D=sum(P[a,a] for a in range(U))
    bad=0
    for y in range(1<<q):
        mask=np.ones(1<<k,dtype=bool)
        par=0
        for i in range(q):
            yi=(y>>i)&1; par^=yi
            mask&=(S[i]==yi)
        cnt=int(mask.sum())
        pred=2**(k-q)+(-1 if par else 1)*D
        if cnt!=pred: bad+=1; print('MISMATCH',r,q,s,d,seed,'valid',valid,'bank',bank,'y',y,cnt,pred)
    return valid,bad
r,q,s,d=map(int,sys.argv[1:5])
for seed in range(int(sys.argv[5])):
    print(seed,run(r,q,s,d,seed),flush=True)
