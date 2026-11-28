#!/usr/bin/env python3
"""gen_t2b.py ID out.lean [--witness JSON] [--split SECONDS] [--jobs N]

Table 2 generator, template of L_meta_45062 (kernel search over pair-encoded wires, bound tables
over 12 subcube cuts, root checks at K = M-2 (all t) and K = M-1 (t >= 1), monotone witness of M gates).
The generic part is copied verbatim from tmpl/t2b_base.lean (= upstream L_meta_45062.lean); the data
(encoding, cut masks, bound rows, root checks and their residue splits, f, witness) are computed here,
with t2b_emu.py (exact Python model of the Lean chk) deciding every check before it is written.
Witness: the same search (t2b_kwit.py, only real circuits accepted, several input orders in parallel, --jobs)
at the first size k where chk(k-1, t=0) is false, i.e. a proven-minimal monotone circuit; fallback heuristic + SAT.
Files: t2b_emu.py t2b_enc.py t2b_kwit.py t2b_wit.py t2b_find.py tmpl/t2b_base.lean.
"""
import sys, os, re, json, time, argparse, itertools
HERE = '/home/ubuntu/pnp_hard/search/table2'
sys.path.insert(0, HERE)
from t2b_emu import Env
from t2b_enc import build
from t2b_wit import find_witness, sim


def sim_ok(circ, T): return sim(circ)[-1] == T and all(o in ('and', 'or') for o, _ in circ)
PNP = '/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp'
BASE = f'{HERE}/tmpl/t2b_base.lean'
BASE_NAME = 'L_meta_45062'
SO = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'


def log(*a):
    print(time.strftime('%H:%M:%S'), *a, file=sys.stderr, flush=True)


def _nest(limbs):
    s = '(' + hex(limbs[0]) + ')'
    for i, l in enumerate(limbs[1:]):
        inner = s if i == 0 else '(' + s + ')'
        s = 'Nat.lor (Nat.shiftLeft ' + inner + ' 64) ' + hex(l)
    return s if len(limbs) > 1 else hex(limbs[0])


def _kw(args):
    T, k, p = args
    from t2b_kwit import kwit_perm
    t0 = time.time(); c = kwit_perm(T, k, p); return p, c, time.time() - t0


def kwit_parallel(T, k, jobs, timeout, nperm=64):
    import multiprocessing as mp, random
    rng = random.Random(0); perms = [list(range(6))]
    while len(perms) < 64:
        q = list(range(6)); rng.shuffle(q)
        if q not in perms: perms.append(q)
    t0 = time.time(); pool = mp.Pool(jobs)
    try:
        it = pool.imap_unordered(_kw, [(T, k, q) for q in perms[:nperm]])
        while time.time() - t0 < timeout:
            try: p, c, dt = it.next(timeout=max(1, timeout - (time.time() - t0)))
            except (mp.TimeoutError, StopIteration): break
            log('kernel-search witness, input order', p, None if c is None else len(c), round(dt, 1), 's')
            if c is not None: return c
    finally:
        pool.terminate()
    log('kernel-search witness: none in', round(time.time() - t0), 's')
    return None


def table_of(stmt):
    m = re.search(r'Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)', stmt)
    return int(m.group(1)) * 2 ** 32 + int(m.group(2)), m.group(0)


def monotone(T):
    return all(not (T >> x & 1) or (T >> (x | (1 << i)) & 1) for x in range(64) for i in range(6))


# ---------------------------------------------------------------- bound rows
def rows(E):
    T = []; out = {}
    for lev in (3, 2, 1):
        R = []
        for c in itertools.combinations(range(12), lev):
            Z = sum(1 << i for i in c)
            Q = E.pr(T, Z)
            if not E.pOk(Z, Q): continue
            L = 0
            while L < 15 and E.okE(Q, (Z, L + 1)): L += 1
            if L >= 1: R.append((Z, L))
        R.sort(); out[lev] = R; T = R + T
        log('rows level', lev, len(R))
    return out


# ---------------------------------------------------------------- root checks
def timed(fn):
    t0 = time.time(); r = fn(); return r, time.time() - t0


def plan_check(E, rt, K, t, split):
    """None if the check fails; else a list of (H, ph) parts (each check false)."""
    r, dt = timed(lambda: E.chk(rt, 0, K, t, E.FF, 1))
    if r: return None, dt
    if dt <= split: return [(E.FF, 1)], dt
    # split by residue class of a.s + x.s mod MM, plus the mv part
    cost = {}
    for res in range(E.MM):
        rr, d = timed(lambda: E.chk(rt, 0, K, t, 1 << res, 0))
        assert not rr
        cost[res] = d
    rr, dmv = timed(lambda: E.chk(rt, 0, K, t, 0, 1)); assert not rr
    bins = []   # first fit decreasing, target split seconds
    for res in sorted(cost, key=lambda r: -cost[r]):
        for b in bins:
            if b[0] + cost[res] <= split: b[0] += cost[res]; b[1].append(res); break
        else: bins.append([cost[res], [res]])
    parts = [(sum(1 << r for r in b[1]), 0) for b in bins] + [(0, 1)]
    return parts, dt


def check_lines(K, t, parts):
    nm = f'k{K}t{t}'
    if parts == [('FF', 1)]:
        return (SO + f'theorem {nm}ok : chk [] rt 0 {K} {t} FF 1 = false := by decide +kernel\n'
                f'lemma {nm} : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 {K} {t} p.1 p.2 = false := one {nm}ok\n')
    s = ''
    for i, (H, ph) in enumerate(parts):
        s += SO + f'theorem {nm}c{i} : chk [] rt 0 {K} {t} ({hex(H)}) {ph} = false := by decide +kernel\n'
    lst = '[' + ', '.join(f'(({hex(H)}), {ph})' for H, ph in parts) + ']'
    s += SO + f'theorem {nm}full : mFull {lst} = true := by decide +kernel\n'
    s += f'lemma {nm} : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 {K} {t} p.1 p.2 = false := by\n'
    s += f'  refine ⟨{lst}, {nm}full, fun p hp => ?_⟩\n'
    s += '  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp\n'
    s += '  rcases hp with ' + ' | '.join(['h'] * len(parts)) + '\n'
    for i in range(len(parts)):
        s += f'  · subst h; exact {nm}c{i}\n'
    return s


def root_section(M, plans):
    K0, K1 = M - 2, M - 1
    s = SO + 'theorem root_p : pOk 0 rt = true := by decide +kernel\n'
    for t in range(0, K0 + 1): s += check_lines(K0, t, plans[(K0, t)])
    for t in range(1, K1 + 1): s += check_lines(K1, t, plans[(K1, t)])
    s += f'lemma iroot : Imp [] 0 {K1} := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n'
    s += '  interval_cases t\n'
    s += ''.join(f'  · exact k{K0}t{t}\n' for t in range(K0)) + f'  · exact k{K0}t{K0})\n'
    s += f'''lemma iroot_pos {{t : ℕ}} {{S : Finset ℕ}} (ht1 : 1 ≤ t) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) {K1} t S) : False := by
  have hmin : ∀ q < {K1}, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := fun q hq => iroot q hq
  have hm0 : Min Z0 (mz 0) (tz 0) {K1} t S := ⟨hl, fun q hq hs => hmin q hq (hs.mono le_rfl (by rintro x (hx | hx); exact hS hx; exact Or.inr hx))⟩
  have htk : t < {M} := by have := hm0.size.2; omega
  apply imp_of_live (L := {M}) (Or.inl rfl) root_p (by norm_num) ir (by omega) hS hl hmin
  right
  interval_cases t
'''
    s += ''.join(f'  · exact k{K1}t{t}\n' for t in range(1, K1 + 1))
    return s


# ---------------------------------------------------------------- formulas
def dnf(mins, var):
    terms = []
    for x in mins:
        vs = [var(i) for i in range(6) if x >> i & 1]
        t = vs[0]
        for v in vs[1:]: t = f'({t} AND {v})'
        terms.append(t)
    e = terms[0]
    for t in terms[1:]: e = f'({e} OR {t})'
    return e


def f_lines(mins):
    fe = dnf(mins, lambda i: f'x {i}').replace(' AND ', ' && ').replace(' OR ', ' || ')
    ee = dnf(mins, lambda i: f'rawP.getD {i} 0').replace(' AND ', ' &&& ').replace(' OR ', ' ||| ')
    return f'def f (x : Fin 6 → Bool) : Bool := {fe}\n', f'def EF : ℕ := {ee}\n'


# ---------------------------------------------------------------- assemble
def assemble(NAME, T, tabtxt, enc, R, M, plans, circ):
    src = open(BASE).read()
    lines = src.split('\n')
    out = []
    i = 0
    rowdone = False
    # identify blocks by anchors
    def idx(pred, start=0):
        for j in range(start, len(lines)):
            if pred(lines[j]): return j
        raise KeyError
    b0 = idx(lambda l: l.startswith('def bigNat_0 '))
    b9 = idx(lambda l: l.startswith('def bigNat_9 '))
    nn = idx(lambda l: l.startswith('def NN : Nat := '))
    sx = idx(lambda l: l.startswith('def segsX '))
    cm = idx(lambda l: l.startswith('def cutMasks '))
    r0 = idx(lambda l: l.startswith('def row3g0 '))
    rpr = idx(lambda l: l.startswith('def pr (T '))
    rtf = idx(lambda l: l.startswith('def rt : List'))
    okall = idx(lambda l: l.startswith('lemma okAll '))
    th0 = idx(lambda l: l.startswith('theorem row3g0ok'), okall) - 2
    rp = idx(lambda l: l.startswith('theorem root_p')) - 2
    opn = idx(lambda l: l.startswith('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity'), rp)
    fdef = idx(lambda l: l.startswith('def f (x : Fin 6'))
    wit = idx(lambda l: l.startswith('def witness : Circuit'))
    # bigNats
    vals = [enc['AA'], enc['HX'], enc['HY']] + enc['rawP'] + [enc['TG']]
    head = lines[:b0]
    big_l = [f'def bigNat_{k} : Nat := {_nest(limbs_of(v))}' for k, v in enumerate(vals)]
    mid1 = lines[b9 + 1:nn]
    nn_l = [f'def NN : Nat := {enc["NN"]}']
    mid2 = lines[nn + 1:sx]
    seg_l = ['def segsX : List (ℕ × ℕ) := ' + fmt_pairs(enc['segsX']), 'def segsY : List (ℕ × ℕ) := ' + fmt_pairs(enc['segsY'])]
    mid3 = lines[sx + 2:cm]
    cm_l = ['def cutMasks : List ℕ := [' + ', '.join('(' + _nest(limbs_of(c)) + ')' for c in enc['cut']) + ']']
    mid4 = lines[cm + 1:r0]
    # rows
    rd = []; th = []; rsimp = []
    for lev in (3, 2, 1):
        rr = R[lev]
        gs = [rr[j:j + 4] for j in range(0, len(rr), 4)]
        Tn = {3: '[]', 2: 'rt3', 1: '(rt2 ++ rt3)'}[lev]
        for g, grp in enumerate(gs):
            rd.append(f'def row{lev}g{g} : List (ℕ × ℕ) := ' + fmt_pairs(grp))
            th.append(SO + f'theorem row{lev}g{g}ok : row{lev}g{g}.all (fun e => okE [] (pr {Tn} e.1) e) = true := by decide +kernel')
        if gs:
            rd.append(f'def rt{lev} : List (ℕ × ℕ) := ' + ' ++ '.join(f'row{lev}g{g}' for g in range(len(gs))))
            proof = f'  simp only [rt{lev}, List.all_append, Bool.and_true, ' + ', '.join(f'row{lev}g{g}ok' for g in range(len(gs))) + ']'
        else:
            rd.append(f'def rt{lev} : List (ℕ × ℕ) := []')
            proof = '  rfl'
        rsimp.append((lev, Tn, proof))
    # order in template: rt3 defs, rt2 defs, rt1 defs (each followed by its rt line) -- same as rd
    mid5 = lines[rpr:th0]   # def pr, def rt, okAll, apI, imp_ts, one
    thm = []
    for t_ in th: thm.append(t_.rstrip('\n'))
    rlem = []
    for lev, Tn, proof in rsimp:
        Tq = {3: '[]', 2: 'rt3', 1: '(rt2 ++ rt3)'}[lev]
        rlem.append(f'theorem r{lev} : rt{lev}.all (fun e => okE [] (pr {Tq} e.1) e) = true := by\n{proof}')
        if lev == 3: rlem.append('lemma i3 : ∀ e ∈ rt3, Imp [] e.1 e.2 := okAll (T := []) r3 (by simp)')
        if lev == 2: rlem.append('lemma i2 : ∀ e ∈ rt2, Imp [] e.1 e.2 := okAll r2 i3')
        if lev == 1: rlem.append('lemma i1 : ∀ e ∈ rt1, Imp [] e.1 e.2 := okAll r1 (apI i2 i3)')
    rlem.append('lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := fun e he => (apI (apI i1 i2) i3) e (List.mem_of_mem_filter he)')
    root = root_section(M, plans).rstrip('\n').split('\n')
    mid6 = lines[opn:fdef]
    fl, el = f_lines(enc['mins'])
    efi = idx(lambda l: l.startswith('def EF '))
    mid7 = lines[efi + 1:wit]
    gates = ', '.join(f'⟨.{o}, [{a}, {b}]⟩' for o, (a, b) in circ)
    wl = ['def witness : Circuit :=', f'  ⟨[{gates}], {6 + len(circ) - 1}⟩']
    tail = lines[wit + 2:]
    body = '\n'.join(head + big_l + mid1 + nn_l + mid2 + seg_l + mid3 + cm_l + mid4 + rd + mid5 + thm + rlem + root + mid6
                     + [fl.rstrip('\n'), el.rstrip('\n')] + mid7 + wl + tail)
    # solve numbers
    body = body.replace('have hws : witness.size = 13 := rfl', f'have hws : witness.size = {M} := rfl')
    body = body.replace('have hge : 13 ≤ gates.length', f'have hge : {M} ≤ gates.length')
    body = body.replace('by_cases hlt2 : gates.length < 12', f'by_cases hlt2 : gates.length < {M - 1}')
    body = body.replace('have heq : gates.length = 12 := by omega', f'have heq : gates.length = {M - 1} := by omega')
    # table and name
    body = body.replace('Nat.testBit (4008241888 * 2 ^ 32 + 4007700608)', tabtxt)
    body = body.replace(BASE_NAME, NAME)
    return body


def limbs_of(n):
    limbs = []
    while True:
        limbs.append(n & ((1 << 64) - 1)); n >>= 64
        if n == 0: break
    return limbs[::-1]


def fmt_pairs(ps): return '[' + ', '.join(f'({a}, {b})' for a, b in ps) + ']'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('id'); ap.add_argument('out')
    ap.add_argument('--witness'); ap.add_argument('--split', type=float, default=0.5); ap.add_argument('--sat-timeout', type=float, default=5400)
    ap.add_argument('--lo', type=int, default=8); ap.add_argument('--lo-timeout', type=float, default=600)
    ap.add_argument('--kwit-timeout', type=float, default=2400); ap.add_argument('--jobs', type=int, default=3); ap.add_argument('--kwit-first', type=float, default=60)
    a = ap.parse_args()
    t00 = time.time()
    g = json.load(open(f'{PNP}/{a.id}.json'))['gap']
    NAME = a.id.replace('-', '_')
    T, tabtxt = table_of(g['statement'])
    assert monotone(T), 'table not monotone'
    enc = build(T)
    E = Env(enc['NN'], enc['AA'], enc['HX'], enc['HY'], enc['rawP'], enc['TG'], enc['cut'])
    t0 = time.time(); R = rows(E); log('rows done', round(time.time() - t0, 1), 's')
    rt = [e for e in R[1] + R[2] + R[3] if e[1] >= 6]
    assert E.pOk(0, rt)
    # witness: given, or heuristic + SAT (descending sizes; a size k is known minimal once chk(k-1, t=0) is false)
    t0 = time.time()
    if a.witness:
        circ = [(o, tuple(ins)) for o, ins in json.loads(a.witness)]
    else:
        # monotone lower bound from the kernel search: largest k with chk(k-1, t=0) false (no circuit of k-1 gates)
        import signal
        def alarm(*_): raise TimeoutError
        signal.signal(signal.SIGALRM, alarm)
        lo = a.lo; circ = None
        while True:
            signal.alarm(int(a.lo_timeout))
            try:
                r, dt = timed(lambda: E.chk(rt, 0, lo, 0, E.FF, 1))
            except TimeoutError:
                r, dt = None, a.lo_timeout
            signal.alarm(0)
            log('chk', lo, 0, '->', r, round(dt, 1), 's')
            if r is not False: break
            lo += 1
            circ = kwit_parallel(T, lo, a.jobs, max(a.kwit_first, 3 * dt), nperm=2 * a.jobs)   # often finds a circuit of lo gates fast
            if circ is not None: break
        log('monotone size >=', lo)
        if circ is None and r:   # the search reached a state at lo gates: replay it (on several input orders in parallel), real circuits only
            circ = kwit_parallel(T, lo, a.jobs, a.kwit_timeout)
        if circ is None: circ = find_witness(T, lo, sat_timeout=a.sat_timeout)
    M = len(circ)
    log('witness', M, 'gates', round(time.time() - t0, 1), 's')
    assert sim_ok(circ, T)
    assert M <= 15
    t0 = time.time(); plans = {}
    for K, ts in ((M - 2, range(M - 1)), (M - 1, range(1, M))):
        for t in ts:
            parts, dt = plan_check(E, rt, K, t, a.split)
            log('check', K, t, 'parts', None if parts is None else len(parts), round(dt, 2), 's')
            if parts is None: raise SystemExit(f'FAIL check K={K} t={t} returns true: bound not provable with this template at M={M}')
            plans[(K, t)] = [('FF', 1)] if parts == [(E.FF, 1)] else parts
    log('root checks', round(time.time() - t0, 1), 's')
    body = assemble(NAME, T, tabtxt, enc, R, M, plans, circ)
    assert f'theorem PEqualNP.Outside.{NAME} : ' + g['statement'] + ' :=' in body, 'final statement differs from gap.statement'
    assert '"' not in body and 'sorry' not in body and 'native_decide' not in body
    open(a.out, 'w').write(body)
    log('wrote', a.out, body.count('\n') + 1, 'lines', 'M =', M, 'total', round(time.time() - t00, 1), 's')


if __name__ == '__main__':
    main()
