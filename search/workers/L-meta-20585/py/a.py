from load import *
cols=[sum(M[u][v]<<u for u in range(128)) for v in range(128)]
print(sum(map(sum,M)), min(map(sum,M)), max(map(sum,M)))
print('distinct rows',len(set(rows)),'distinct cols',len(set(cols)))
def rank2(vs):
    basis={}
    for x in vs:
        while x:
            h=x.bit_length()-1
            if h in basis: x^=basis[h]
            else: basis[h]=x;break
    return len(basis)
print('rank2',rank2(rows))
for u in range(16): print(''.join('#' if x else '.' for x in M[u]))
