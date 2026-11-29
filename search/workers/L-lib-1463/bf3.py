import sys
def run(N,p,q,L):
    full=(1<<(1<<N))-1
    lit={v:sum(1<<z for z in range(1<<N) if z>>v&1) for v in range(N)}
    # state: (tt, poscount, negcount) minimal per tt? keep set
    S={1:set()}
    for v in range(N):
        S[1].add((lit[v],1,0)); S[1].add((full^lit[v],0,1))
    for c in range(2,L+1):
        cur=set()
        for a in range(1,c//2+1):
            for (t1,p1,n1) in S[a]:
                for (t2,p2,n2) in S[c-a]:
                    for t in (t1&t2,t1|t2):
                        cur.add((t,p1+p2,n1+n2)); cur.add((full^t,n1+n2,p1+p2))
        S[c]=cur
    zero=sum(1<<z for z in range(1<<N) if bin(z).count('1')<=p-1)
    one=sum(1<<z for z in range(1<<N) if bin(z).count('1')>=N-q+1)
    f=set()
    for c in S:
        for (t,P,Nn) in S[c]:
            if t&zero==0 and t&one==one: f.add((c,P,Nn))
    print(N,p,q,sorted(f)[:12])
run(*map(int,sys.argv[1:]))
