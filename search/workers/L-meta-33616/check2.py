import random, sys
def run(r,q,s,d,seed):
    rng=random.Random(seed)
    k=q*s; u=d-s; N=1<<k; FULL=(1<<N)-1
    # bitslice of identity word: bit i of w over all w
    def slice_bit(i):
        # pattern: blocks of 2^i zeros then 2^i ones
        blk=((1<<(1<<i))-1)<<(1<<i)
        period=1<<(i+1)
        x=0; rep=blk; L=period
        while L<N:
            rep|=rep<<L; L*=2
        return rep&FULL
    Wsl=[slice_bit(i) for i in range(k)]
    def rot(h,x):  # x list of k slices; left rotate: new bit (i+h)%k = old bit i
        h%=k
        return [x[(i-h)%k] for i in range(k)]
    def xorl(a,b): return [p^q_ for p,q_ in zip(a,b)]
    def const(c): return [FULL if (c>>i)&1 else 0 for i in range(k)]
    def step(w): return [w[i]^((FULL^w[(i+1)%k])&w[(i+2)%k]) for i in range(k)]
    def state(col,name,c):
        g=2 if col else 1
        x=xorl(rot(3 if col else 1,Wsl),const(name))
        for j in range(r):
            y=xorl(xorl(x,rot(g,x)),rot(k-g,x))
            x=xorl(xorl(step(y),rot(3*(j+1)+1 if col else 2*j,Wsl)),const(c[j]))
        return x
    reach=lambda col:7*r-2 if col else 5*r-3
    delay=lambda col:3*r+1 if col else 2*r-2
    nr,nc=rng.randrange(N),rng.randrange(N)
    cr=[rng.randrange(N) for _ in range(r)]; cc=[rng.randrange(N) for _ in range(r)]
    off=rng.randrange(k); bank=[(rng.random()<0.5) and (7*r-2<=d) for _ in range(q)]
    p=[(off+i*s)%k for i in range(q)]
    st={b:state(b,nc if b else nr, cc if b else cr) for b in set(bank)}
    T=[st[bank[i]][(p[i]+delay(bank[i]))%k] for i in range(q)]
    valid=all(reach(b)<=d for b in bank)
    M=N-1
    def rotw(h,w):
        h%=k; return ((w<<h)|(w>>(k-h)))&M
    U=1<<u
    Ks=[]
    for i in range(q):
        Km=[[0]*U for _ in range(U)]
        for b in range(U):
            for z in range(1<<(s-1)):
                base=(z<<1)|(b<<(s+1))
                h0=(T[i]>>rotw(p[i],base))&1; h1=(T[i]>>rotw(p[i],base|(1<<s)))&1
                if h0!=h1: Km[z%U][b]+= -1 if h0 else 1
        Ks.append(Km)
    P=[[int(a==b) for b in range(U)] for a in range(U)]
    for Km in Ks:
        P=[[sum(P[a][c]*Km[c][b] for c in range(U)) for b in range(U)] for a in range(U)]
    D=sum(P[a][a] for a in range(U))
    bad=0
    for y in range(1<<q):
        mask=FULL; par=0
        for i in range(q):
            yi=(y>>i)&1; par^=yi
            mask&= T[i] if yi else FULL^T[i]
        cnt=bin(mask).count('1')
        pred=2**(k-q)+(-1 if par else 1)*D
        if cnt!=pred: bad+=1; print('MISMATCH y',y,cnt,pred,'valid',valid,'bank',bank,'off',off)
    return valid,bad,D
r,q,s,d=map(int,sys.argv[1:5])
for seed in range(int(sys.argv[5])):
    print(seed,run(r,q,s,d,seed),flush=True)
