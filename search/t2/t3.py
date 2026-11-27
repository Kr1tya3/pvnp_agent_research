import sys, itertools, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
E = [(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(4,6),(1,7),(2,7),(3,7),(5,7)]; n = 8; NR = 256
f = lambda r: int(any((r >> u) & 1 and (r >> v) & 1 for u, v in E))
def search(s, allow_not):
    pool = IDPool(); cl = []
    sel = lambda g, k, w: pool.id(('s', g, k, w)); op = lambda g, o: pool.id(('o', g, o))
    val = lambda w, r: pool.id(('v', w, r))
    ops = ['and', 'or'] + (['not'] if allow_not else [])
    for g in range(s):
        cl += CardEnc.equals([op(g, o) for o in ops], 1, vpool=pool, encoding=EncType.pairwise).clauses
        for k in (0, 1):
            cl += CardEnc.equals([sel(g, k, w) for w in range(n + g)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    for r in range(NR):
        for w in range(n): cl.append([val(w, r)] if (r >> w) & 1 else [-val(w, r)])
        for g in range(s):
            v = val(n + g, r); a = pool.id(('a', g, r)); b = pool.id(('b', g, r))
            for k, x in ((0, a), (1, b)):
                for w in range(n + g): cl += [[-sel(g, k, w), -val(w, r), x], [-sel(g, k, w), val(w, r), -x]]
            A, O = op(g, 'and'), op(g, 'or')
            cl += [[-A, -v, a], [-A, -v, b], [-A, v, -a, -b], [-O, v, -a], [-O, v, -b], [-O, -v, a, b]]
            if allow_not:
                N = op(g, 'not'); cl += [[-N, v, a], [-N, -v, -a]]
        cl.append([val(n + s - 1, r)] if f(r) else [-val(n + s - 1, r)])
    if allow_not: cl += CardEnc.atmost([op(g, 'not') for g in range(s)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    with Solver(name='cadical195', bootstrap_with=cl) as S:
        if not S.solve(): return None
        m = set(x for x in S.get_model() if x > 0); C = []
        for g in range(s):
            o = next(o for o in ops if op(g, o) in m)
            ins = [w for k in (0, 1) for w in range(n + g) if sel(g, k, w) in m]
            C.append((o, ins if o != 'not' else ins[:1]))
        return C
for s in range(1, 12):
    t0 = time.time(); C = search(s, False)
    print('mono s', s, 'SAT' if C else 'UNSAT', f'{time.time()-t0:.1f}s', flush=True)
    if C: mono = s; print(C); break
for s in range(mono - 1, 0, -1):
    t0 = time.time(); C = search(s, True)
    print('full s', s, 'SAT' if C else 'UNSAT', f'{time.time()-t0:.1f}s', C or '', flush=True)
    if not C: break
