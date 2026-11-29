E=[(0,1),(2,3),(4,5),(6,7),(0,4),(2,4),(5,6)]
from collections import Counter
mn=min(bin(c).count('1') for c in range(256) if all(c>>a&1 or c>>b&1 for a,b in E))
cnt=Counter((c&1,c>>2&1) for c in range(256) if bin(c).count('1')==4 and all(c>>a&1 or c>>b&1 for a,b in E))
print(mn,cnt)
