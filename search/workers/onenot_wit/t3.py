import sys, time, re, json; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot')
import kwit
st=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/%s.json'%sys.argv[1]))['gap']['statement']
L=list(map(int,re.search(r'decide \(∃ i < \(\[([\d, ]+)\]',st).group(1).split(', ')));E=[(L[2*i],L[2*i+1]) for i in range(len(L)//2)]
F=kwit.ftable(E); k=int(sys.argv[2])
for seed in range(int(sys.argv[3]),100):
    t0=time.time(); c=kwit.anneal(F,k,iters=int(sys.argv[4]),seed=seed)
    print(seed, c is not None and kwit.check(c,E), round(time.time()-t0,1), c, flush=True)
    if c: break
