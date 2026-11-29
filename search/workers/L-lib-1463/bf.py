import sys, itertools
def run(N,p,q):
    full=(1<<(1<<N))-1
    lit={}
    for v in range(N):
        t=0
        for z in range(1<<N):
            if z>>v&1: t|=1<<z
        lit[v]=t
    # states by cost: dict cost-> set of (tt,mask,bad)
    S={}
    S[1]=set()
    for v in range(N):
        S[1].add((lit[v],1<<v,False)); S[1].add((full^lit[v],1<<v,True))
    L=p*q
    for c in range(2,L+1):
        cur=set()
        for a in range(1,c//2+1):
            b=c-a
            for (t1,m1,b1) in S[a]:
                for (t2,m2,b2) in S[b]:
                    bad=b1 or b2 or (m1&m2)!=0
                    m=m1|m2
                    for t in (t1&t2,t1|t2):
                        cur.add((t,m,bad)); cur.add((full^t,m,bad))
        S[c]=cur
        print('cost',c,len(cur),file=sys.stderr)
    zero=0;one=0
    for z in range(1<<N):
        pc=bin(z).count('1')
        if pc<=p-1: zero|=1<<z
        if pc>=N-q+1: one|=1<<z
    found=[]
    for c in range(1,L+1):
        for (t,m,bad) in S[c]:
            if t&zero==0 and t&one==one:
                found.append((c,bin(m).count('1'),bad))
    print(N,p,q,sorted(set(found)))
run(*map(int,sys.argv[1:]))
