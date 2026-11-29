import sys
def run(N,p,q):
    full=(1<<(1<<N))-1
    lit={}
    for v in range(N):
        t=0
        for z in range(1<<N):
            if z>>v&1: t|=1<<z
        lit[v]=t
    S={1:set()}
    for v in range(N):
        S[1].add((lit[v],1<<v,0,False)); S[1].add((full^lit[v],0,1<<v,False))
    L=p*q
    for c in range(2,L+1):
        cur=set()
        for a in range(1,c//2+1):
            b=c-a
            for (t1,P1,N1,r1) in S[a]:
                for (t2,P2,N2,r2) in S[b]:
                    rep=r1 or r2 or ((P1|N1)&(P2|N2))!=0
                    P=P1|P2;Nm=N1|N2
                    for t in (t1&t2,t1|t2):
                        cur.add((t,P,Nm,rep)); cur.add((full^t,Nm,P,rep))
        S[c]=cur
        print('cost',c,len(cur),file=sys.stderr)
    zero=0;one=0
    for z in range(1<<N):
        pc=bin(z).count('1')
        if pc<=p-1: zero|=1<<z
        if pc>=N-q+1: one|=1<<z
    found=set()
    for c in range(1,L+1):
        for (t,P,Nm,rep) in S[c]:
            if t&zero==0 and t&one==one:
                found.add((c,bin(P).count('1'),bin(Nm).count('1'),rep))
    print(N,p,q,sorted(found))
run(*map(int,sys.argv[1:]))
