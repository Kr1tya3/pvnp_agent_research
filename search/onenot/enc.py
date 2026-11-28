# Encoding of the graph function into the 49595-template data.
def encode(n, E):
    edges=[(1<<a)|(1<<b) for a,b in E]
    f=lambda x: any(x&e==e for e in edges)
    N=1<<n
    ind=[y for y in range(N) if not f(y)]
    mis=[y for y in ind if all(f(y|1<<i) for i in range(n) if not y>>i&1)]
    special=set(mis)|{0}
    pts=[x for x in range(N) if f(x) and x not in edges][:64]
    assert len(pts)==64, len(pts)
    X=[x for x in range(N) if f(x) and any(not f(x&~(1<<i)) for i in range(n) if x>>i&1)]
    Xg=[]
    for x in X:
        ys=set(x&~(1<<i) for i in range(n) if x>>i&1 and not f(x&~(1<<i)))
        if x in edges: ys|=special
        Xg.append((x,sorted(ys)))
    Y=[y for y in range(N) if not f(y) and (y==0 or any(f(y|1<<i) for i in range(n) if not y>>i&1))]
    Yg=[]
    for y in Y:
        xs=set(y|1<<i for i in range(n) if not y>>i&1 and f(y|1<<i))
        if y in special: xs|=set(edges)
        Yg.append((y,sorted(xs)))
    # layout
    pos=63; segsX=[]; segsY=[]; pairs=[]
    for x,ys in Xg:
        s=pos
        for y in ys: pos+=1; pairs.append((pos,x,y))
        pos+=1; segsX.append((s,pos))
    for y,xs in Yg:
        s=pos
        for x in xs: pos+=1; pairs.append((pos,x,y))
        pos+=1; segsY.append((s,pos))
    NN=pos+1
    AA=0
    for p,x,y in pairs: AA|=1<<p
    HX=0
    for s in segsX: HX|=1<<s[1]
    HY=0
    for s in segsY: HY|=1<<s[1]
    P=[]
    for i in range(n):
        v=0
        for j,x in enumerate(pts):
            if x>>i&1: v|=1<<j
        for p,x,y in pairs:
            if x>>i&1: v|=1<<p
            if y>>i&1: v|=1<<(NN+p)
        P.append(v)
    TG=(2**64-1)|AA
    return dict(NN=NN,AA=AA,HX=HX,HY=HY,P=P,TG=TG,segsX=segsX,segsY=segsY,pts=pts)
