# Monotone AND/OR witness for a 6-input table: randomized decomposition heuristic, then SAT (find.py) at the target size.
import random, subprocess, os, re, json, time, sys
FULL = (1 << 64) - 1
XV = [sum(1 << r for r in range(64) if (r >> i) & 1) for i in range(6)]
FIND = '/home/ubuntu/pnp_hard/search/find'
PY = '/home/ubuntu/pnp_hard/venv/bin/python'


def cof(f, i, b):
    g = 0
    for r in range(64):
        rr = (r | (1 << i)) if b else (r & ~(1 << i))
        if (f >> rr) & 1: g |= 1 << r
    return g


def sim(circ):
    w = list(XV)
    for o, (a, b) in circ: w.append(w[a] & w[b] if o == 'and' else w[a] | w[b])
    return w


class Builder:
    def __init__(self, rng):
        self.rng = rng; self.w = list(XV); self.idx = {v: i for i, v in enumerate(XV)}; self.gates = []
    def gate(self, o, a, b):
        va, vb = self.w[a], self.w[b]
        v = va & vb if o == 'and' else va | vb
        if v in self.idx: return self.idx[v]
        self.gates.append((o, (a, b))); self.w.append(v); self.idx[v] = len(self.w) - 1
        return self.idx[v]
    def make(self, f):
        if f in self.idx: return self.idx[f]
        # try one gate from existing wires
        ws = list(self.idx.items()); self.rng.shuffle(ws)
        for va, a in ws:
            for vb, b in ws:
                if va & vb == f: return self.gate('and', a, b)
                if va | vb == f: return self.gate('or', a, b)
        cands = []
        for i in range(6):
            f0, f1 = cof(f, i, 0), cof(f, i, 1)
            if f0 == f1: continue
            cands.append(i)
        i = self.rng.choice(cands)
        f0, f1 = cof(f, i, 0) & f, cof(f, i, 1)
        f0 = cof(f, i, 0)
        mode = self.rng.random()
        if f0 == 0:
            return self.gate('and', i, self.make(f1))
        if f1 == FULL:
            return self.gate('or', i, self.make(f0))
        if mode < 0.5:   # f = f0 | (x & f1)
            a = self.make(f0); b = self.make(f1); c = self.gate('and', i, b); return self.gate('or', a, c)
        else:            # f = f1 & (x | f0)
            b = self.make(f1); a = self.make(f0); c = self.gate('or', i, a); return self.gate('and', b, c)


def prune(circ, T):
    w = sim(circ); out = w.index(T)
    need = set(); st = [out]
    while st:
        u = st.pop()
        if u < 6 or u in need: continue
        need.add(u); o, (a, b) = circ[u - 6]; st += [a, b]
    order = sorted(need); ren = {i: i for i in range(6)}; nc = []
    for u in order:
        o, (a, b) = circ[u - 6]; nc.append((o, (ren[a], ren[b]))); ren[u] = 5 + len(nc)
    return nc


def heuristic(T, tries=20000, seed=1):
    rng = random.Random(seed); best = None
    for _ in range(tries):
        B = Builder(rng); B.make(T)
        c = prune(B.gates, T)
        if best is None or len(c) < len(best): best = c
    return best


def sat(T, k, timeout=5400, minmax=True):
    env = dict(os.environ, FIND_SYM='1')
    if minmax: env['FIND_MINMAX'] = '1'
    try:
        out = subprocess.run([PY, '/home/ubuntu/pnp_hard/search/table2/t2b_find.py', f'tabm_6_{T}', str(k)], cwd=FIND, env=env,
                             capture_output=True, text=True, timeout=timeout).stdout
    except subprocess.TimeoutExpired:
        return 'timeout'
    m = re.search(r'verified (\[.*\])', out)
    if not m: return 'unsat' if 'UNSAT' in out else 'error'
    c = [(o, tuple(ins)) for o, ins in json.loads(m.group(1))]
    return c if sim(c)[-1] == T else 'error'


def find_witness(T, lo, sat_timeout=5400, log=lambda *a: print(time.strftime('%H:%M:%S'), *a, file=sys.stderr, flush=True)):
    """lo: proven lower bound on the monotone size. Heuristic first; SAT (min/max rows) at size lo, then lo+1, ..."""
    t0 = time.time(); best = heuristic(T, 5000)
    log('heuristic witness', len(best), 'gates', round(time.time() - t0, 1), 's')
    k = lo
    while k < len(best):
        t0 = time.time(); r = sat(T, k, sat_timeout)
        log('SAT', k, r if isinstance(r, str) else 'SAT', round(time.time() - t0, 1), 's')
        if not isinstance(r, str): return r
        k += 1
    return best


if __name__ == '__main__':
    T = int(sys.argv[1]); t0 = time.time(); h = heuristic(T, int(sys.argv[2]) if len(sys.argv) > 2 else 20000)
    print(len(h), json.dumps(h), round(time.time() - t0, 1))


def anneal(T, k, iters=400000, seed=0, init=None):
    rng = random.Random(seed)
    if init and len(init) <= k:
        c = [list((o, list(ins))) for o, ins in init]
        while len(c) < k: c.insert(0, ['and', [0, 1]]); c = [[o, [a + 1 if a >= 6 else a for a in ins]] for o, ins in c[:1]] + [[o, [a + 1 if a >= 6 else a for a in ins]] for o, ins in c[1:]]
    else:
        c = [[rng.choice(('and', 'or')), [rng.randrange(6 + g), rng.randrange(6 + g)]] for g in range(k)]
    def cost(c):
        w = list(XV)
        for o, (a, b) in c: w.append(w[a] & w[b] if o == 'and' else w[a] | w[b])
        return bin(w[-1] ^ T).count('1')
    cur = cost(c); best = cur; temp = 2.0
    for it in range(iters):
        g = rng.randrange(k); old = (c[g][0], list(c[g][1]))
        r = rng.random()
        if r < 0.2: c[g][0] = 'or' if c[g][0] == 'and' else 'and'
        else: c[g][1][rng.randrange(2)] = rng.randrange(6 + g)
        nw = cost(c)
        if nw <= cur or rng.random() < pow(2.718, (cur - nw) / temp):
            cur = nw
            if cur == 0: return [(o, tuple(ins)) for o, ins in c]
        else: c[g][0], c[g][1] = old
        temp = max(0.05, 2.0 * (1 - it / iters))
    return None
