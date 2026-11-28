#!/usr/bin/env python3
"""gen_t2.py ID out.lean [--witness JSON] [--kmax K]

Table 2 family generator: for the statement of .pnp/<ID>.json
  forall s, HasCircuitSize 6 (table T) s -> exists monotone C, C.size <= s, C computes T
write a complete proof.  Template: the merged L_meta_36232 (signed live-state search over 128 sampled
(true, false) pairs, with memo levels); only the data change:
  * a monotone witness circuit of M gates (exact SAT search, find.py), M minimal among the sizes tried;
  * 128 sample pairs (all boundary edges of T, rest filled with random true/false pairs), checked by an exact
    Python model of the Lean search (sim.py) to make search (M-2) reject;
  * memo levels: the exact sets of canonical live states reached at chosen depths, hashed into buckets.
Proof: a circuit with a NOT gate has more than M-2 binary gates (search rejects), so size >= M.
"""
import sys, os, re, json, random, subprocess, time, argparse
HERE = '/home/ubuntu/pnp_hard/search/table2'
sys.path.insert(0, HERE)
import sim
from pairs import edges, pool, rows_of
PNP = '/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp'
FIND = '/home/ubuntu/pnp_hard/search/find'
PY = '/home/ubuntu/pnp_hard/venv/bin/python'


def log(*a):
    print(time.strftime('%H:%M:%S'), *a, file=sys.stderr, flush=True)


# ---------------------------------------------------------------- monotone witness
def witness(T, kmin=7, kmax=11, grace=900, hard=5400):
    """smallest SAT k in [kmin, kmax] (runs at most 3 find.py at a time); cached in cache/<T>.json"""
    cf = f'{HERE}/cache/{T}.json'
    if os.path.exists(cf):
        d = json.load(open(cf)); return d['k'], d['circ']
    found = {}; unsat = set(); procs = {}; ks = list(range(kmin, kmax + 1)); t0 = time.time(); tsat = None
    env = dict(os.environ, FIND_SYM='1')
    while True:
        # launch
        while len(procs) < 3 and ks:
            k = ks.pop(0)
            procs[k] = subprocess.Popen([PY, 'find.py', f'tabm_6_{T}', str(k)], cwd=FIND, env=env,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for k, p in list(procs.items()):
            if p.poll() is not None:
                out = p.stdout.read(); del procs[k]
                m = re.search(r'verified (\[.*\])', out)
                if m: found[k] = json.loads(m.group(1)); log('witness', k, 'SAT'); tsat = tsat or time.time()
                else: unsat.add(k); log('witness', k, 'UNSAT')
        if found:
            best = min(found)
            pending = [k for k in procs if k < best]
            if not pending or time.time() - tsat > grace:
                for k, p in procs.items(): p.kill()
                json.dump({'k': best, 'circ': found[best]}, open(cf, 'w'))
                return best, found[best]
            for k in [k for k in procs if k > best]: procs.pop(k).kill()
            ks = [k for k in ks if k < best]
        elif not procs and not ks:
            raise SystemExit('no monotone circuit found up to kmax')
        if time.time() - t0 > hard and found:
            continue
        time.sleep(2)


# ---------------------------------------------------------------- sample pairs
def levels_of(n, vs, cap):
    sim.children.cache_clear(); sim.opt.cache_clear(); sim.tree.cache_clear()
    L = sim.level0(n, vs); out = [L]; tot = len(L)
    for k in range(n, 0, -1):
        if any(sim.isgoal(c[1]) for c in L): return None
        L = sim.level(L); out.append(L); tot += len(L)
        if tot > cap: return 'cap'
        if not L: break
    if any(sim.isgoal(c[1]) for c in L): return None
    return out


def choose_pairs(T, n, tries=6, cap=400000, seed=1):
    rnd = random.Random(seed); E = edges(T); P = [p for p in pool(T) if p not in E]
    best = None
    for t in range(tries):
        ps = E[:128] if len(E) >= 128 else E + (rnd.sample(P, 128 - len(E)) if t else [])
        vs, ps = rows_of(ps)
        if len(set(vs)) < 6: continue
        L = levels_of(n, vs, cap)
        if not isinstance(L, list): log('pairs try', t, L); continue
        sc = sum(len(x) for x in L)
        log('pairs try', t, [len(x) for x in L])
        if best is None or sc < best[0]: best = (sc, ps, vs, L)
    if best is None: raise SystemExit(f'search {n} does not reject with these sample pairs')
    return best[1:]


# ---------------------------------------------------------------- Lean text
def w64(w):
    return [(w >> s) & ((1 << 64) - 1) for s in (192, 128, 64, 0)]


def row_text(w):
    a = w64(w); return '(' + ' ++ '.join(f'0x{x:016x}#64' for x in a) + ' : BitVec 256)'


def hashS(nb, c):
    acc = c[0]
    for w in c[1]: acc = (acc * 31 + w) % 1000003
    return acc % nb


def chunks(total, size):
    out = []; a = 0
    while a < total:
        s = min(size, total - a); out.append(s); a += s
    return out


def gen(ID, outp, wit=None, kmax=11):
    if os.path.exists(f'{PNP}/{ID}.json'):
        st = json.load(open(f'{PNP}/{ID}.json'))['gap']['statement']
    else:   # a merged instance: take the statement from its file on upstream/main
        src = subprocess.run(['git', 'show', f'upstream/main:lean/PEqualNP/Outside/{ID.replace(chr(45), chr(95))}.lean'],
                             cwd='/home/ubuntu/pnp_hard/pequalnp-proofs', capture_output=True, text=True, check=True).stdout
        st = re.search(r'theorem PEqualNP\.Outside\.\w+ :\n    (.*) := by\n', src).group(1)
    A, B = map(int, re.search(r'Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)', st).groups())
    assert st.startswith('∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (')
    T = A * 2 ** 32 + B
    assert all(not (T >> r) & 1 or (T >> (r | 1 << i)) & 1 for r in range(64) for i in range(6)), 'not monotone'
    NAME = ID.replace('-', '_')
    t0 = time.time()
    if wit: M, circ = len(wit), wit
    else: M, circ = witness(T, kmax=kmax)
    log('witness size', M, f'{time.time()-t0:.0f}s')
    n = M - 2
    ps, vs, L = choose_pairs(T, n)
    sizes = [len(x) for x in L]; log('levels', sizes, f'{time.time()-t0:.0f}s')
    # plan: direct decide if the whole tree is small; else memo levels n-2 .. kb, base at kb
    sim.tree.cache_clear()
    tree = sum(sim.tree(n, c) for c in L[0])
    log('tree', tree)
    head = open(f'{HERE}/tmpl/head.lean').read()
    tail = open(f'{HERE}/tmpl/tail.lean').read()
    head = head.replace('L_meta_36232', NAME).replace('4277074664 * 2 ^ 32 + 4276943560', f'{A} * 2 ^ 32 + {B}')
    head = head.replace('(reject : search 8 inputs = false)', f'(reject : search {n} inputs = false)')
    head = head.replace('    8 < binaryCost gs := by', f'    {n} < binaryCost gs := by')
    head = head.replace('search_complete ht 8 inputs', f'search_complete ht {n} inputs')
    tail = tail.replace('L_meta_36232', NAME).replace('change 10 ≤ s', f'change {M} ≤ s')
    tail = re.sub(r'theorem PEqualNP\.Outside\.' + NAME + r' :\n    .*? := by\n', f'theorem PEqualNP.Outside.{NAME} :\n    {st} := by\n', tail, flags=re.S)
    assert st in tail
    o = [head, '']
    o.append('def rows : List W :=\n  [' + ',\n   '.join(row_text(w) for w in vs) + ']\n')
    gl = ', '.join(f'⟨.{op}, [{ins[0]}, {ins[1]}]⟩' for op, ins in circ)
    o.append(f'def witness : Circuit :=\n  ⟨[{gl}], {6 + M - 1}⟩\n')
    o.append('def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d\n')
    SO = 'set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n'
    if tree <= 2500:
        o.append(SO + f'theorem reject : search {n} rows = false := by\n  decide +kernel\n')
    else:
        kb = 5 if n >= 7 else max(1, n - 2)
        memo = list(range(n - 2, kb - 1, -1))   # memo levels (remaining depth k), top expands d = 2
        idx = {k: n - k for k in memo}           # L[i] = states with remaining depth n - i
        o.append('''theorem stage {J d g nb : ℕ} {nxt : List (List (List (ℕ × List W)))} {L : List (ℕ × List W)}
    {s : List ℕ} (hN : FalseAt J nxt.flatten.flatten)
    (h : windowsG (chunkB (fun c => !inB2 g nb nxt c) d) L 0 s = true) : FalseAt (J + d) L := by
  have hS : ∀ c, (fun c => !inB2 g nb nxt c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g nb nxt c = true := by simpa using hc
    exact hN c (inB2_mem hin)
  have hP : ∀ c ∈ L.drop 0, optB (fun c => !inB2 g nb nxt c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g nb nxt c) d c.1 c.2 = false) ?_ s 0 h
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  intro c hc
  exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))

theorem base {J : ℕ} {bk : List (List (List (ℕ × List W)))} {s : List ℕ}
    (h : windowsF J bk.flatten 0 s = true) : FalseAt J bk.flatten.flatten := by
  have := falseAt_of_windowsF s 0 h
  simpa using this
''')
        # wire dictionary
        zid = {}
        for k in memo:
            for c in L[idx[k]]:
                for w in c[1]:
                    if w not in zid: zid[w] = len(zid)
        for w, i in zid.items():
            a = w64(w); o.append(f'def z{i} : W := mkw ' + ' '.join(f'0x{x:016x}' for x in a))
        o.append('')
        G = 16; params = {}
        for k in memo:
            S = L[idx[k]]
            nb = max(G, -(-max(1, len(S) // 3) // G) * G)
            bk = [[] for _ in range(nb)]
            for c in S: bk[hashS(nb, c)].append(c)
            params[k] = (nb, bk)
            grp = [bk[i:i + G] for i in range(0, nb, G)]
            st_ = lambda c: f'({c[0]},[' + ','.join(f'z{zid[w]}' for w in c[1]) + '])'
            body = ',\n   '.join('[' + ','.join('[' + ','.join(st_(c) for c in b) + ']' for b in g) + ']' for g in grp)
            o.append(SO + f'def bk{k} : List (List (List (ℕ × List W))) :=\n  [{body}]\n')
        thm = lambda nm, prop: SO + f'theorem {nm} : {prop} := by\n  decide +kernel\n'
        def windows(prefix, f, Ls, total, size, kind):
            cs = chunks(total, size); a = 0; names = []
            for j, s in enumerate(cs):
                if kind == 'G': o.append(thm(f'{prefix}{j}', f'{f} (({Ls}.drop {a}).take {s}) = true'))
                else: o.append(thm(f'{prefix}{j}', f'{f} (({Ls}.drop {a}).take {s}).flatten = true'))
                names.append(f'{prefix}{j}'); a += s
            o.append(thm(f'{prefix}end', f'(({Ls}.drop {a})).isEmpty = true'))
            ex = f'windows{kind}_nil {prefix}end'
            for nm in reversed(names): ex = f'windows{kind}_cons {nm} ({ex})'
            return cs, ex
        # base level
        nbk, _ = params[kb]
        cs, ex = windows(f'q{kb}_', f'chunkOK {kb}', f'bk{kb}.flatten', nbk, max(1, nbk // 6 + 1), 'F')
        o.append(f'theorem wq{kb} : windowsF {kb} bk{kb}.flatten 0 {cs} = true :=\n  {ex}\n')
        o.append(f'theorem f{kb} : FalseAt {kb} bk{kb}.flatten.flatten := base wq{kb}\n')
        for k in memo[-2::-1]:
            nb1, _ = params[k - 1]; m = len(L[idx[k]])
            f = f'chunkB (fun c => !inB2 {G} {nb1} bk{k-1} c) 1'
            cs, ex = windows(f'q{k}_', f, f'bk{k}.flatten.flatten', m, 500, 'G')
            o.append(f'theorem wq{k} : windowsG ({f}) bk{k}.flatten.flatten 0 {cs} = true :=\n  {ex}\n')
            o.append(f'theorem f{k} : FalseAt {k} bk{k}.flatten.flatten := stage (J := {k-1}) (d := 1) f{k-1} wq{k}\n')
        top = memo[0]; nbt, _ = params[top]; m0 = len(L[0])
        cs, ex = windows('qt_', f'chunkB (fun c => !inB2 {G} {nbt} bk{top} c) {n - top}', f'(level0 {n} rows)', m0, 1, 'G')
        o.append(f'theorem wqt : windowsG (chunkB (fun c => !inB2 {G} {nbt} bk{top} c) {n - top}) (level0 {n} rows) 0 {cs} = true :=\n  {ex}\n')
        o.append(f'theorem ftop : FalseAt {n} (level0 {n} rows) := stage (J := {top}) (d := {n - top}) f{top} wqt\n')
        o.append(f'theorem reject : search {n} rows = false := search_of_false ftop\n')
    o.append(tail)
    txt = '\n'.join(o)
    assert '"' not in txt and 'sorry' not in txt and 'native_decide' not in txt
    os.makedirs(os.path.dirname(os.path.abspath(outp)), exist_ok=True)
    open(outp, 'w').write(txt)
    log('wrote', outp, 'M', M, 'n', n, 'tree', tree, f'{time.time()-t0:.0f}s')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('id'); ap.add_argument('out'); ap.add_argument('--witness'); ap.add_argument('--kmax', type=int, default=11)
    a = ap.parse_args()
    gen(a.id, a.out, json.loads(a.witness) if a.witness else None, a.kmax)
