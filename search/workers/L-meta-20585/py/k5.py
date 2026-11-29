import json,re
s=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/L-meta-20582.json'))['gap']['statement']
lst=re.search(r'\(\[(0x[^\]]*)\]',s).group(1)
rows=[int(x,16) for x in lst.split(',')]
print(len(rows))
r2=[0xf2bc7573, 0x59092a9d, 0xc443c8c2, 0x1d58483a, 0x1b7982bb, 0xa8882290, 0x74d0fd25, 0x00041402, 0x6879a8a5, 0xd65a6f1a, 0x7455fba3, 0x24508c1a, 0x3050a010, 0x68658ad5, 0x10a00735, 0x5e55690e, 0x6ab804a4, 0x00b01458, 0xf447af40, 0x00b07351, 0xa88c2290, 0x40d9d7bc, 0x40241486, 0x54058082, 0x6891afb9, 0x50ddf79e, 0x553080be, 0x28c180f8, 0x6ac8ae9e, 0xa6860e80, 0x20508c18, 0x10f01050]
print(rows==r2)
for r in rows: print(''.join('#' if r>>v&1 else '.' for v in range(32)), bin(r).count('1'))
