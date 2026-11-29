import sys, json
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
G=int(sys.argv[2]) if len(sys.argv)>2 else 200266944; a,b,c=(map(int,sys.argv[3].split(",")) if len(sys.argv)>3 else (0,4,1))
E=[(i,j) for j in range(8) for i in range(j) if G>>(j*(j-1)//2+i)&1]
s=int(sys.argv[1]); n=10
ops=['and','or','not']
pool=IDPool(); cl=[]
sel=lambda g,k,w: pool.id(('s',g,k,w)); op=lambda g,o: pool.id(('o',g,o)); val=lambda w,r: pool.id(('v',w,r))
W=n+s
outv=lambda t,w: pool.id(('out',t,w))
for g in range(s):
    cl+=CardEnc.equals([op(g,o) for o in ops],1,vpool=pool,encoding=EncType.pairwise).clauses
    for k in (0,1): cl+=CardEnc.equals([sel(g,k,w) for w in range(n+g) if w not in (8,9)],1,vpool=pool,encoding=EncType.seqcounter).clauses
    for k in (0,1): cl+=[[-sel(g,k,8)],[-sel(g,k,9)]]
    for w0 in range(n+g):
        for w1 in range(w0,n+g): cl.append([-sel(g,0,w0),-sel(g,1,w1),op(g,'not')])
for t in range(3): cl+=CardEnc.equals([outv(t,w) for w in range(W)],1,vpool=pool,encoding=EncType.seqcounter).clauses
import os
PRE=os.environ.get('PRE','')
for g,item in enumerate([t for t in PRE.split(';') if t]):
    o,ins=item.split(':'); ins=[int(v) for v in ins.split(',')]
    cl.append([op(g,o)]); cl.append([sel(g,0,ins[0])])
    if len(ins)>1: cl.append([sel(g,1,ins[1])])
if os.environ.get('NOTTAPS'):
    cl+=[[op(s-2,'not')],[op(s-1,'not')],[outv(1,n+s-2)],[outv(2,n+s-1)],[sel(s-2,0,n)],[sel(s-1,0,n+1)]]
for h in range(s):
    cl.append([sel(g,k,n+h) for g in range(h+1,s) for k in (0,1)]+[outv(t,n+h) for t in range(3)])
for w in range(n): cl.append([-outv(0,w)])
for r in range(256):
    x=[(r>>i)&1 for i in range(8)]+[0,1]
    cov=all(x[i] or x[j] for i,j in E)
    for w in range(n): cl.append([val(w,r)] if x[w] else [-val(w,r)])
    for g in range(s):
        v=val(n+g,r); A=pool.id(('a',g,r)); B=pool.id(('b',g,r))
        for k,y in ((0,A),(1,B)):
            for w in range(n+g): cl+=[[-sel(g,k,w),-val(w,r),y],[-sel(g,k,w),val(w,r),-y]]
        An,O,N=op(g,'and'),op(g,'or'),op(g,'not')
        cl+=[[-An,-v,A],[-An,-v,B],[-An,v,-A,-B],[-O,v,-A],[-O,v,-B],[-O,-v,A,B],[-N,v,A],[-N,-v,-A]]
    tg=[int(cov)]
    if cov: tg+= [x[a]^x[b], x[b]^x[c]]
    for t,tv in enumerate(tg):
        for w in range(W): cl.append([-outv(t,w), val(w,r) if tv else -val(w,r)])
with Solver(name='cadical195',bootstrap_with=cl) as S:
    ok=S.solve(); print(s,'SAT' if ok else 'UNSAT',flush=True)
    if ok:
        m=set(z for z in S.get_model() if z>0); C=[]
        for g in range(s):
            o=next(o for o in ops if op(g,o) in m)
            ins=[w for k in (0,1) for w in range(n+g) if sel(g,k,w) in m]
            C.append((o,ins[:1] if o=='not' else ins))
        outs=[next(w for w in range(W) if outv(t,w) in m) for t in range(3)]
        print(json.dumps({'gates':C,'outs':outs}))
