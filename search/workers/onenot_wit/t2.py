import sys, time, re, json; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot'); sys.setrecursionlimit(1000000)
import kwit
from enc import encode
T=open('/home/ubuntu/pnp_hard/search/onenot/template_49595.lean').read()
rt=[]
for lv in ('rt1','rt2','rt3'):
    s=re.search(r'(?m)^def %s : List \(ℕ × ℕ\) := (\[.*\])$'%lv,T).group(1)
    rt+=[tuple(map(int,p)) for p in re.findall(r'\((\d+), (\d+)\)',s)]
st=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/L-meta-49595.json'))['gap']['statement']
L=list(map(int,re.search(r'decide \(∃ i < \(\[([\d, ]+)\]',st).group(1).split(', ')));E=[(L[2*i],L[2*i+1]) for i in range(len(L)//2)]
thr=int(sys.argv[1]); k=int(sys.argv[2])
Q=[e for e in rt if e[1]>=thr]
enc=encode(8,E); env=kwit.OnEnv(enc,kwit.ftable(E)); env.deadline=time.time()+float(sys.argv[3])
t0=time.time()
try: r=env.chk(Q,0,k,0,env.FF,1)
except TimeoutError: r='TO'
print(thr,k,len(Q),r,env.found and len(env.found),env.nodes,round(time.time()-t0,1))
