import itertools
MON = ['and', 'or']; FULL = ['and', 'or', 'not']
def bits(ws): return sum(1 << w for w in ws)
def rep(n, m, A, ops):   # rows: one row wire u, one column wire n+v
    return n + m, [(bits([u, n + v]), int(A(u, v))) for u in range(n) for v in range(m)], ops, False
def table(n, T, ops, notgate=False): return n, [(r, (T >> r) & 1) for r in range(1 << n)], ops, notgate
def get(name):
    if name == '18625':   # 7-cycle on weight 1 and 2 inputs
        rows = [(bits([a]), 0) for a in range(7)] + [(bits([a, b]), int(b == (a + 1) % 7 or a == (b + 1) % 7)) for a, b in itertools.combinations(range(7), 2)]
        return 7, rows, MON, False
    if name == '18564': return rep(5, 5, lambda u, v: v == (u + 1) % 5 or u == (v + 1) % 5, MON)
    if name == '18626': return rep(7, 7, lambda u, v: v == (u + 1) % 7 or u == (v + 1) % 7, MON)
    if name == '18259': return rep(7, 7, lambda u, v: u != v, MON)
    if name == '17394': return rep(8, 8, lambda u, v: u // 4 == v // 4 and u % 4 != v % 4, MON)
    if name == '17166': return rep(5, 5, lambda a, b: (b - a) % 5 in (0, 1, 3), FULL)
    if name == '16081': return table(5, 0xeae8e880, MON)
    if name.startswith('na'): return table(5, int(name[2:]), FULL, 'any')
    if name in ('pm3m', 'pm3f'):
        T = 0
        for r in range(512):
            x = [(r >> i) & 1 for i in range(9)]
            if any(x[a] and x[3 + b] and x[6 + c] for a, b, c in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]): T |= 1 << r
        return table(9, T, MON if name == 'pm3m' else FULL)
    if name.startswith('dc'):   # double crown: row u to every column but u and u+1 mod n
        k = int(name[2:]); return rep(k, k, lambda u, v: v != u and v != (u + 1) % k, MON)
    if name == '11867': return rep(8, 8, lambda u, v: (7583035862004050432 >> (8 * u + v)) & 1, MON)
    if name == '19171': return rep(4, 4, lambda u, v: (6078 >> (4 * u + v)) & 1, FULL)
    if name.startswith('twolit_'):   # twolit_<n>_<mask>: inputs with one or two 1s, target bit n*min+max, AND/OR/NOT
        _, k, M = name.split('_'); k, M = int(k), int(M)
        rows = [(bits(sorted({i, j})), (M >> (k * min(i, j) + max(i, j))) & 1) for i in range(k) for j in range(i, k)]
        return k, rows, FULL, False
    if name.startswith('twolitm_'):   # same, AND/OR only
        _, k, M = name.split('_'); k, M = int(k), int(M)
        rows = [(bits(sorted({i, j})), (M >> (k * min(i, j) + max(i, j))) & 1) for i in range(k) for j in range(i, k)]
        return k, rows, MON, False
    if name.startswith('reprf_'):   # reprf_<n>_<m>_<mask>: n x m bipartite graph, AND/OR/NOT
        _, a, b, M = name.split('_'); a, b, M = int(a), int(b), int(M); return rep(a, b, lambda u, v: (M >> (b * u + v)) & 1, FULL)
    if name.startswith('repr_'):   # repr_<n>_<m>_<mask>: n x m bipartite graph, AND/OR only
        _, a, b, M = name.split('_'); a, b, M = int(a), int(b), int(M); return rep(a, b, lambda u, v: (M >> (b * u + v)) & 1, MON)
    if name.startswith('repm_'):   # repm_<n>_<mask>: n x n bipartite graph, AND/OR only
        _, k, M = name.split('_'); k, M = int(k), int(M); return rep(k, k, lambda u, v: (M >> (k * u + v)) & 1, MON)
    if name.startswith('repn_'):   # repn_<n>_<mask>: n x n bipartite graph, full basis
        _, k, M = name.split('_'); k, M = int(k), int(M); return rep(k, k, lambda u, v: (M >> (k * u + v)) & 1, FULL)
    if name.startswith('m4_'):   # m4_<mask>: 4x4 bipartite graph, full basis
        M = int(name[3:]); return rep(4, 4, lambda u, v: (M >> (4 * u + v)) & 1, FULL)
    if name in ('g11017', 'g11017m'):
        E = [(0,4),(0,5),(1,5),(0,6),(2,6),(3,6),(1,7),(2,7),(4,7),(1,8),(3,8),(5,8)]
        T = sum(1 << r for r in range(512) if any((r >> u) & 1 and (r >> v) & 1 for u, v in E))
        return table(9, T, FULL if name == 'g11017' else MON)
    if name.startswith('mon6_'): return table(6, int(name[5:]), MON)
    if name.startswith('full6_'): return table(6, int(name[6:]), FULL)
    if name == 'k4g':   # K4 detection in K5 on 10 edge bits (monotone): minimal true + maximal false points
        terms = [(4,5,6,7,8,9),(0,2,3,5,6,9),(0,1,3,4,6,8),(0,1,2,4,5,7),(1,2,3,7,8,9)]
        g = lambda r: any(all((r >> i) & 1 for i in t) for t in terms)
        T = [r for r in range(1024) if g(r) and not any(g(r & ~(1 << i)) for i in range(10) if (r >> i) & 1)]
        F = [r for r in range(1024) if not g(r) and all(g(r | (1 << i)) for i in range(10) if not (r >> i) & 1)]
        return 10, [(r, 1) for r in T] + [(r, 0) for r in F], MON, False
    if name == 'maj7':
        T = sum(1 << r for r in range(128) if bin(r).count('1') >= 4)
        return table(7, T, FULL)
    if name.startswith('rowsjson_'):   # rowsjson_<file>: {"n":..,"rows":[[int,0/1],..],"ops":"mon"|"full"}
        import json as _j; d = _j.load(open(name[len('rowsjson_'):]))
        return d['n'], [tuple(r) for r in d['rows']], (MON if d['ops'] == 'mon' else FULL), False
    if name.startswith('tabm_') or name.startswith('tabf_'):   # tabm_<n>_<T> / tabf_<n>_<T>: n-input table, AND/OR or AND/OR/NOT
        _, n, T = name.split('_'); return table(int(n), int(T), MON if name.startswith('tabm_') else FULL)
    if name == 'crown8': return rep(8, 8, lambda u, v: u != v, MON)
    if name.startswith('nt'):   # nt<table>: 5-input, NOT on a gate, none dead
        return table(5, int(name[2:]), FULL, True)
    raise KeyError(name)
