import sys,json
f,id=sys.argv[1],sys.argv[2]
s=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/%s.json'%id))['gap']['statement'].strip()
t=open(f).read()
name=id.replace('-','_')
print('stmt ok', ('theorem PEqualNP.Outside.%s :\n%s :='%(name,s)) in t, 'quotes', t.count('"'), 'sorry', t.count('sorry')+t.count('native_decide'))
