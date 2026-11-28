import re,sys
src=open(sys.argv[1]).read()
rows=re.search(r'def rows : List W :=\s*\[(.*?)\]\n',src,re.S).group(1)
vs=[]
for m in re.finditer(r'\((0x[0-9a-f]+)#64 \+\+ (0x[0-9a-f]+)#64 \+\+ (0x[0-9a-f]+)#64 \+\+ (0x[0-9a-f]+)#64',rows):
    a=[int(x,16) for x in m.groups()]; vs.append((a[0]<<192)|(a[1]<<128)|(a[2]<<64)|a[3])
A,B=map(int,re.search(r'Nat.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)',src).groups()); T=A*2**32+B
pts=[sum(((vs[i]>>k)&1)<<i for i in range(6)) for k in range(256)]
pairs=[(pts[k],pts[128+k]) for k in range(128)]
assert all((T>>p)&1 for p,q in pairs) and all(not (T>>q)&1 for p,q in pairs)
print(len(set(pairs)), sorted(set(p for p,q in pairs)), sorted(set(q for p,q in pairs)))
print(pairs)
