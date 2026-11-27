import sys, json, time
from pysat.formula import IDPool
from pysat.solvers import Solver
rows = json.loads(sys.argv[1]); NC = int(sys.argv[2]); k = int(sys.argv[3]); color = int(sys.argv[4])  # cover entries == color
NR = len(rows); M = [[(rows[i] >> j) & 1 for j in range(NC)] for i in range(NR)]
pool = IDPool(); cl = []
R = lambda t, i: pool.id(('R', t, i)); C = lambda t, j: pool.id(('C', t, j))
for t in range(k):
    for i in range(NR):
        for j in range(NC):
            if M[i][j] != color: cl.append([-R(t, i), -C(t, j)])
for i in range(NR):
    for j in range(NC):
        if M[i][j] == color:
            zs = []
            for t in range(k):
                z = pool.id(('z', t, i, j)); cl += [[-z, R(t, i)], [-z, C(t, j)]]; zs.append(z)
            cl.append(zs)
t0 = time.time()
with Solver(name='cadical195', bootstrap_with=cl) as S:
    ok = S.solve(); print('k', k, 'SAT' if ok else 'UNSAT', f'{time.time()-t0:.1f}s')
    if ok:
        m = set(x for x in S.get_model() if x > 0)
        L = [([i for i in range(NR) if R(t, i) in m], [j for j in range(NC) if C(t, j) in m]) for t in range(k)]
        L = [r for r in L if r[0] and r[1]]
        # verify
        good = all(M[i][j] == color for a, b in L for i in a for j in b) and all(any(i in a and j in b for a, b in L) for i in range(NR) for j in range(NC) if M[i][j] == color)
        print('verified', good, 'rects', len(L)); print(json.dumps(L))
