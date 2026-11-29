import json,re
d=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/L-meta-20585.json'))
s=d['gap']['statement']
lst=re.search(r'\(\[(0x[^\]]*)\]',s).group(1)
rows=[int(x,16) for x in lst.split(',')]
assert len(rows)==128
M=[[(rows[u]>>v)&1 for v in range(128)] for u in range(128)]
