# AND/OR witness for the onenot generator from the template's own kernel search (t2b_kwit.py, same idea).
# Python model of chk (t2b_emu.Env, with the 49595-template differences: 8 inputs, kz from rawP, tst without
# the cov test, MM = 214).  The t = 0 branch (no NOT gate) is replayed as a forward circuit search: a final
# single-wire state is accepted only if the gates on the path form a real AND/OR circuit computing the graph
# function on all 256 inputs.  Several input orders run in parallel; sizes are tried from hi downwards.
import sys, os, time, json, itertools, random, multiprocessing as mp
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/onenot')
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/table2')
from t2b_emu import Env
from enc import encode

N = 8
XT = [sum(1 << x for x in range(256) if x >> i & 1) for i in range(N)]   # input truth tables


def ftable(E):
    edges = [(1 << a) | (1 << b) for a, b in E]
    return sum(1 << x for x in range(256) if any(x & e == e for e in edges))


def sim(circ):
    w = list(XT)
    for o, (a, b) in circ: w.append(w[a] & w[b] if o == 'and' else w[a] | w[b])
    return w


def prune(circ, out):
    need = set(); st = [out]
    while st:
        u = st.pop()
        if u < N or u in need: continue
        need.add(u); o, (a, b) = circ[u - N]; st += [a, b]
    ren = {i: i for i in range(N)}; nc = []
    for u in sorted(need):
        o, (a, b) = circ[u - N]; nc.append((o, (ren[a], ren[b]))); ren[u] = N - 1 + len(nc)
    return nc


def check(circ, E):
    """the statement's definitions: fan-in two AND/OR gates, gate g reads wires < N + g, output = last gate,
    f x = OR over edges (x a && x b) for every x : Fin 8 -> Bool."""
    edges = [(a, b) for a, b in E]
    for g, (o, ins) in enumerate(circ):
        if o not in ('and', 'or') or len(ins) != 2 or not all(0 <= i < N + g for i in ins): return False
    for x in range(256):
        w = [bool(x >> i & 1) for i in range(N)]
        for o, (a, b) in circ: w.append((w[a] and w[b]) if o == 'and' else (w[a] or w[b]))
        if w[-1] != any(w[a] and w[b] for a, b in edges): return False
    return len(circ) > 0


class OnEnv(Env):
    def __init__(self, enc, target):
        rawP = enc['P']
        super().__init__(enc['NN'], enc['AA'], enc['HX'], enc['HY'], rawP, enc['TG'], None, MM=214)
        self.stack = []; self.found = None; self.target = target
        self.deadline = None; self.nodes = 0
        m = self.mz(0)
        self.idx0 = {}
        for i, p in enumerate(rawP): self.idx0.setdefault(p & m, i)

    def kz(self, Z):
        x = 0
        for i in range(8):
            if Z >> i & 1: x |= (self.rawP[i] | (self.rawP[i] >> self.NN)) & self.FULL
        return x

    def tst(self, d, l, e, v, F): return self.tstCore(d, l, e, v, F)

    def fuel0(self): return False

    def circuit(self):
        idx = dict(self.idx0); circ = []
        for o, a, c, s in self.stack:
            if s in idx or a not in idx or c not in idx: continue
            circ.append((o, (idx[a], idx[c]))); idx[s] = N - 1 + len(circ)
        return circ

    def term(self, v):
        if self.found is not None: return True
        if len(v) != 1: return False
        circ = self.circuit()
        w = sim(circ)
        if self.target not in w[N:]: return False
        self.found = prune(circ, N + w[N:].index(self.target)); return True

    def mid(self, f, m, g, e, n, z, v, a, c, da, dc, s, x, y):
        self.nodes += 1
        if self.deadline and (self.nodes & 1023) == 0 and time.time() > self.deadline: raise TimeoutError
        self.stack.append(('and' if s == (a.s & c.s) else 'or', a.s, c.s, s))
        try: return Env.mid(self, f, m, g, e, n, z, v, a, c, da, dc, s, x, y)
        finally: self.stack.pop()


def permE(E, p): return [(p[a], p[b]) for a, b in E]


def search(E, p, k, timeout):
    """search on the graph with vertex i renamed p[i]; returns a circuit for the original graph, None
    (search finished without a witness) or 'timeout'"""
    Ep = permE(E, p)
    enc = encode(N, Ep)
    env = OnEnv(enc, ftable(Ep)); env.deadline = time.time() + timeout
    try: env.chk([], 0, k, 0, env.FF, 1)
    except TimeoutError: return 'timeout'
    except RecursionError: return 'timeout'
    if env.found is None: return None
    inv = {p[i]: i for i in range(N)}
    c = [(o, tuple(inv[x] if x < N else x for x in ins)) for o, ins in env.found]
    return c if check(c, E) else None


def _job(a):
    E, p, k, timeout = a
    sys.setrecursionlimit(1000000)
    t0 = time.time(); r = search(E, p, k, timeout)
    return p, k, r, time.time() - t0


def perms(seed=0, count=64):
    rng = random.Random(seed); out = [tuple(range(N))]
    while len(out) < count:
        q = list(range(N)); rng.shuffle(q); q = tuple(q)
        if q not in out: out.append(q)
    return out


def find(E, hi=15, lo=1, procs=3, timeout=600, total=3600, orders=6,
         log=lambda *a: print(time.strftime('%H:%M:%S'), *a, file=sys.stderr, flush=True)):
    """descend from hi: at each size k run `orders` input orders (procs at a time) until one finds a witness
    with at most k gates; then k = len(witness) - 1.  Stops when every order finished (or timed out) at some
    size without a witness, or after `total` seconds.  Returns the list of witnesses (smallest last)."""
    t_end = time.time() + total; wits = []; k = hi
    ctx = mp.get_context('fork')
    with ctx.Pool(procs) as pool:
        while k >= lo and time.time() < t_end:
            tl = max(1, min(timeout, t_end - time.time()))
            jobs = [(E, p, k, tl) for p in perms(count=orders)]
            got = None; stats = []
            for p, kk, r, dt in pool.imap_unordered(_job, jobs):
                stats.append((r if isinstance(r, str) or r is None else len(r), round(dt, 1)))
                if r not in (None, 'timeout') and got is None:
                    got = r; log('kwit k=%d order %s: %d gates in %.1fs' % (k, ''.join(map(str, p)), len(r), dt)); break
            if got is None:
                log('kwit k=%d: no witness' % k, stats); break
            wits.append([[o, list(ins)] for o, ins in got])
            k = len(got) - 1
            pool.terminate(); pool = ctx.Pool(procs)
        pool.terminate()
    return wits


if __name__ == '__main__':
    sys.setrecursionlimit(1000000)
    s = open(sys.argv[1]).read()
    if s.strip().startswith('{'): s = json.loads(s)['gap']['statement']
    import re
    L = list(map(int, re.search(r'decide \(∃ i < \(\[([\d, ]+)\]', s).group(1).split(', ')))
    E = [(L[2 * i], L[2 * i + 1]) for i in range(len(L) // 2)]
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 15
    t0 = time.time(); W = find(E, hi, timeout=float(os.environ.get('KWIT_TIMEOUT', '600')), total=float(os.environ.get('KWIT_TOTAL', '3600')))
    print(len(W[-1]) if W else None, json.dumps(W[-1]) if W else '', round(time.time() - t0, 1))


# ---------------------------------------------------------------- annealing (C, anneal8.c) on the critical rows
import subprocess
ANNEAL = '/home/ubuntu/pnp_hard/search/onenot/anneal8'


def rows_of(E):
    edges = [(1 << a) | (1 << b) for a, b in E]
    f = lambda x: any(x & e == e for e in edges)
    mis = [y for y in range(256) if not f(y) and all(f(y | 1 << i) for i in range(N) if not y >> i & 1)]
    return [(x, 1) for x in edges] + [(y, 0) for y in mis]


def anneal_args(E):
    R = rows_of(E); assert len(R) <= 64
    X = [sum(1 << j for j, (x, _) in enumerate(R) if x >> i & 1) for i in range(N)]
    Fv = sum(1 << j for j, (_, b) in enumerate(R) if b)
    return ['%x' % v for v in X] + ['%x' % Fv]


def anneal_find(E, k, seeds, seconds, procs=3, iters=4000000):
    """run anneal8 for k gates with the given seeds, procs at a time; first checked circuit or None"""
    base = [ANNEAL] + anneal_args(E) + [str(k)]
    seeds = list(seeds); run = []
    try:
        while seeds or run:
            while seeds and len(run) < procs:
                s = seeds.pop(0)
                run.append(subprocess.Popen(base + [str(s), str(seconds), str(iters)], stdout=subprocess.PIPE, text=True))
            p = run.pop(0); out = p.communicate()[0].split()
            if out and out[0] == 'OK':
                c = [(out[i], (int(out[i + 1]), int(out[i + 2]))) for i in range(1, len(out), 3)]
                c = prune(c, N + len(c) - 1)
                if check(c, E): return c
    finally:
        for p in run: p.kill()
    return None
