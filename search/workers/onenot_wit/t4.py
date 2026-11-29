import sys, time, re, json; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot'); import kwit
a=sys.argv[1]; st=open(a).read() if a.endswith('.lean') else json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/%s.json'%a))['gap']['statement']
L=list(map(int,re.search(r'decide \(∃ i < \(\[([\d, ]+)\]',st).group(1).split(', ')));E=[(L[2*i],L[2*i+1]) for i in range(len(L)//2)]
print(len(E), len(kwit.rows_of(E)))
k=int(sys.argv[2]); t0=time.time(); c=kwit.anneal_find(E,k,range(int(sys.argv[3])),float(sys.argv[4]),iters=int(sys.argv[5]))
print(k, c and len(c), round(time.time()-t0,1), json.dumps(c))
