import sys,time
sys.path.insert(0,'/home/ubuntu/pnp_hard/search/table2')
from t2b_enc import build
from t2b_emu import Env
from gen_t2b import rows
T=int(sys.argv[1]); enc=build(T)
E=Env(enc['NN'],enc['AA'],enc['HX'],enc['HY'],enc['rawP'],enc['TG'],enc['cut'])
t0=time.time(); R=rows(E); rt=[e for e in R[1]+R[2]+R[3] if e[1]>=6]; print('rows',round(time.time()-t0,1),'rt',rt,flush=True)
for K in range(int(sys.argv[2]),16):
    t0=time.time(); r=E.chk(rt,0,K,0,E.FF,1); print('K',K,'t0',r,round(time.time()-t0,1),flush=True)
    if r: break
