from load import *
cols=[sum(M[u][v]<<u for u in range(128)) for v in range(128)]
print(sorted(bin(r).count('1') for r in rows))
print(sorted(bin(r).count('1') for r in cols))
