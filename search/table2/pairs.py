"""Choose 128 (true, false) sample pairs for a 6-input monotone table so that the Lean search n rejects with a small tree."""
import sys, random, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/table2')
import sim
def rows_of(pairs):
    pairs = (list(pairs) * 128)[:128] if len(pairs) < 128 else list(pairs)
    vs = []
    for i in range(6):
        v = 0
        for k, (p, q) in enumerate(pairs):
            if (p >> i) & 1: v |= 1 << k
            if (q >> i) & 1: v |= 1 << (128 + k)
        vs.append(v)
    return vs, pairs
class Cap(Exception): pass
def cost(T, n, pairs, cap=200000):
    """returns (tree, levels) or None if search succeeds (pair set too weak) or the cap is hit"""
    vs, _ = rows_of(pairs)
    if len(set(vs)) < 6: return None
    sim.children.cache_clear(); sim.opt.cache_clear(); sim.tree.cache_clear()
    L = sim.level0(n, vs); k = n; levels = [len(L)]; total = len(L); allL = [L]
    while k > 0 and L:
        for c in L:
            if sim.isgoal(c[1]): return None
        L = sim.level(L); k -= 1; levels.append(len(L)); total += len(L)
        if total > cap: return 'cap'
    for c in L:
        if sim.isgoal(c[1]): return None
    tr = sum(sim.tree(n, c) for c in allL[0])
    return tr, levels
def pool(T):
    P = [p for p in range(64) if (T >> p) & 1]; Q = [q for q in range(64) if not (T >> q) & 1]
    return [(p, q) for p in P for q in Q]
def edges(T):
    return [(p, p ^ (1 << i)) for p in range(64) if (T >> p) & 1 for i in range(6) if (p >> i) & 1 and not (T >> (p ^ (1 << i))) & 1]
if __name__ == '__main__':
    T = int(sys.argv[1]); n = int(sys.argv[2])
    E = edges(T); print('edges', len(E), 'pool', len(pool(T)))
    print(cost(T, n, E[:128]))
