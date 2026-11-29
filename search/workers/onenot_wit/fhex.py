import sys, re, json; sys.path.insert(0,'/home/ubuntu/pnp_hard/search/onenot'); import kwit
st=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/%s.json'%sys.argv[1]))['gap']['statement'] if not sys.argv[1].endswith('.lean') else open(sys.argv[1]).read()
L=list(map(int,re.search(r'decide \(∃ i < \(\[([\d, ]+)\]',st).group(1).split(', ')))
E=[(L[2*i],L[2*i+1]) for i in range(len(L)//2)]; F=kwit.ftable(E)
print(' '.join('%x'%(F>>(64*j)&(2**64-1)) for j in range(4)))
