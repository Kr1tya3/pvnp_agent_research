import sys,time
sys.path.insert(0,'/home/ubuntu/pnp_hard/search/table2')
from parse import load
from t2b_emu import Env
d=load(sys.argv[1])
E=Env(d['NN'],d['bigNat_0'],d['bigNat_1'],d['bigNat_2'],[d['bigNat_%d'%i] for i in range(3,9)],d['bigNat_9'],d['cut'])
rows=d['rows']; rt=[e for e in rows[1]+rows[2]+rows[3] if e[1]>=6]
for kt in sys.argv[2:]:
    K,t=map(int,kt.split(','))
    t0=time.time(); r=E.chk(rt,0,K,t,E.FF,1); print(K,t,r,round(time.time()-t0,2),flush=True)
