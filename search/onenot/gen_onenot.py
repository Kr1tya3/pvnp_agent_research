#!/usr/bin/env python3
"""gen_onenot.py <statement-file | ID> <out.lean> [--name NAME] [--work DIR]
Writes a complete proof for the family 'At fan-in two, one NOT gate saves nothing on edges ...'
from the L_meta_49595 template: new encoding data, lower-bound table rt, hash splits, AND/OR witness."""
import sys, os, re, json, time, subprocess, itertools
HERE = '/home/ubuntu/pnp_hard/search/onenot'
sys.path.insert(0, HERE)
from enc import encode
from simp import restricted_size
import mkeval
LEAN_DIR = '/home/ubuntu/pnp_hard/pequalnp-proofs/lean'
TEMPLATE = HERE + '/template_49595.lean'
TNAME = 'L_meta_49595'
HEAVY_MS = int(os.environ.get('ONENOT_HEAVY_MS', '4000'))   # entries above this get their own decide
SPLIT_MS = int(os.environ.get('ONENOT_SPLIT_MS', '12000'))  # chk runs above this are hash split
PART_MS = int(os.environ.get('ONENOT_PART_MS', '8000'))     # target eval cost per split part
MM = 214

def log(*a):
    print(time.strftime('%H:%M:%S'), *a, file=sys.stderr, flush=True)

def lean_run(path, timeout=None):
    cmd = 'source ~/.elan/env; cd %s && lake env lean %s' % (LEAN_DIR, path)
    p = subprocess.run(['bash', '-c', cmd], capture_output=True, text=True, timeout=timeout)
    return p.stdout + p.stderr

def bignat(v):
    if v < 2 ** 64: return hex(v)
    ch = []
    while v:
        ch.append(v & (2 ** 64 - 1)); v >>= 64
    ch.reverse()
    e = hex(ch[0])
    for c in ch[1:]:
        e = 'Nat.lor (Nat.shiftLeft %s 64) %s' % (e if e.startswith('0x') else '(' + e + ')', hex(c))
    return e

def get_statement(arg):
    if os.path.exists(arg):
        s = open(arg).read().strip()
        if s.startswith('{'): s = json.loads(s)['gap']['statement']
        name = None
    else:
        s = json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/%s.json' % arg))['gap']['statement']
        name = arg.replace('-', '_')
    return s.strip(), name

def parse_stmt(s):
    n = int(re.search(r'Fin (\d+) → Bool', s).group(1))
    L = list(map(int, re.search(r'decide \(∃ i < \(\[([\d, ]+)\]', s).group(1).split(', ')))
    E = [(L[2 * i], L[2 * i + 1]) for i in range(len(L) // 2)]
    k = s.rfind('(List.ofFn x) = decide (')
    dec = s[k + len('(List.ofFn x) = '):]
    return n, E, dec

def find_witness(n, E, hi=15):
    # descend from hi while SAT; returns smallest SAT size found and all witnesses
    edges = [(1 << a) | (1 << b) for a, b in E]
    f = lambda x: any(x & e == e for e in edges)
    rows = [(x, 1) for x in edges] + [(y, 0) for y in range(1 << n) if not f(y) and all(f(y | 1 << i) for i in range(n) if not y >> i & 1)]
    spec = os.path.join(WORK, 'rows.json')
    json.dump({'n': n, 'rows': rows, 'ops': 'mon'}, open(spec, 'w'))
    best = None; wits = []
    for s in range(hi, 0, -1):
        env = dict(os.environ)
        if os.environ.get('ONENOT_SYM', '1') == '1': env['FIND_SYM'] = '1'
        try:
            p = subprocess.run(['/home/ubuntu/pnp_hard/venv/bin/python', '/home/ubuntu/pnp_hard/search/find/find.py', 'rowsjson_' + spec, str(s), os.environ.get('ONENOT_SOLVER', 'glucose4')], capture_output=True, text=True, env=env, timeout=int(os.environ.get('ONENOT_SAT_TIMEOUT', '900')))
        except subprocess.TimeoutExpired:
            log('find', s, 'timeout'); break
        log('find', s, p.stdout.strip().split('\n')[0])
        m = re.search(r'verified (.*)', p.stdout)
        if not m: break
        best = s; wits.append(json.loads(m.group(1)))
    return best, wits

def instantiate(T, name, enc, n, E, stmt, dec, rtblock=None, rootblock=None, wit=None, LAO=None):
    T = T.replace(TNAME, name)
    vals = [enc['AA'], enc['HX'], enc['HY']] + enc['P'] + [enc['TG']]
    for k, v in enumerate(vals):
        T = re.sub(r'(?m)^def bigNat_%d : Nat := .*$' % k, lambda m: 'def bigNat_%d : Nat := %s' % (k, bignat(v)), T)
    T = re.sub(r'(?m)^def NN : Nat := \d+$', 'def NN : Nat := %d' % enc['NN'], T)
    fmt = lambda L: '[' + ', '.join('(%d, %d)' % p for p in L) + ']'
    T = re.sub(r'(?m)^def segsX : .*$', lambda m: 'def segsX : List (ℕ × ℕ) := ' + fmt(enc['segsX']), T)
    T = re.sub(r'(?m)^def segsY : .*$', lambda m: 'def segsY : List (ℕ × ℕ) := ' + fmt(enc['segsY']), T)
    fdef = 'def f (x : Fin 8 → Bool) : Bool := ' + ' || '.join('(x %d && x %d)' % e for e in E)
    T = re.sub(r'(?m)^def f \(x : Fin 8 → Bool\) : Bool := .*$', lambda m: fdef, T)
    ef = None
    for a, b in E:
        t = '(rawP.getD %d 0 &&& rawP.getD %d 0)' % (a, b)
        ef = t if ef is None else '(%s ||| %s)' % (ef, t)
    T = re.sub(r'(?m)^def EF : ℕ := .*$', lambda m: 'def EF : ℕ := ' + ef, T)
    if rtblock is not None:
        i = T.index('def rt3 : List')
        j = T.index('lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3\n') + len('lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3\n')
        k1 = T.index('def pr (T : List'); k2 = T.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem r3 :')
        T = T[:i] + rtblock[0] + T[k1:k2] + rtblock[1] + T[j:]
    if rootblock is not None:
        i = T.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem root_p')
        j = T.index('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit')
        T = T[:i] + rootblock + T[j:]
    if wit is not None:
        g = ', '.join('⟨.%s, [%s]⟩' % (o, ', '.join(map(str, ins))) for o, ins in wit)
        T = re.sub(r'(?m)^def onWit : List Gate := .*$', lambda m: 'def onWit : List Gate := [' + g + ']', T)
        T = re.sub(r'(?m)^  rcases hg with rfl( \| rfl)* <;> simp$', lambda m: '  rcases hg with rfl' + ' | rfl' * (len(wit) - 1) + ' <;> simp', T)
        out = n + len(wit) - 1
        T = T.replace('Circuit.eval ⟨onWit, 22⟩', 'Circuit.eval ⟨onWit, %d⟩' % out)
        T = T.replace('exact ⟨onWit, 22, onWitBasis', 'exact ⟨onWit, %d, onWitBasis' % out)
        T = T.replace('have hw : onWit.length = 15 := rfl', 'have hw : onWit.length = %d := rfl' % len(wit))
        T = T.replace('have hge : 15 ≤ gates.length := by', 'have hge : %d ≤ gates.length := by' % LAO)
        T = T.replace('by_cases hlt2 : gates.length < 14', 'by_cases hlt2 : gates.length < %d' % (LAO - 1))
        T = T.replace('have heq : gates.length = 14 := by omega', 'have heq : gates.length = %d := by omega' % (LAO - 1))
    T = re.sub(r'(?m)^theorem onGraphCorrect : ∀ x : Fin 8 → Bool, f x = .*$', lambda m: 'theorem onGraphCorrect : ∀ x : Fin 8 → Bool, f x = ' + dec + ' := by', T)
    lines = T.split('\n')
    for idx, ln in enumerate(lines):
        if ln.startswith('theorem onFinal :') or ln.startswith('theorem PEqualNP.Outside.'):
            assert lines[idx + 1].startswith('∀ (gates'), lines[idx + 1][:40]
            lines[idx + 1] = stmt + ' :=' + (' by' if ln.startswith('theorem onFinal') else '')
    return '\n'.join(lines)

def zs(k): return [z for z in range(256) if bin(z).count('1') == k]

def run_driver(T0, name, main, tag):
    ev = os.path.join(WORK, 'ev_%s_%s.lean' % (name, tag))
    drv = open(HERE + '/driver.lean.in').read()
    for a, b in [('@NAME@', name), ('@LOG@', '"%s"' % os.path.join(WORK, 'stream_%s.out' % tag)), ('@Q3@', '\"r3\"'), ('@Q2@', '\"r2\"'), ('@Q1@', '\"r1\"'), ('@QP@', '\"root\"'),
                 ('@Z3@', str(zs(3))), ('@Z2@', str(zs(2))), ('@Z1@', str(zs(1))), ('@HEAVY@', str(HEAVY_MS)), ('@SPLIT@', str(SPLIT_MS)), ('@MAIN@', main)]:
        drv = drv.replace(a, b)
    lines = [l + '\n' for l in T0.split('\n')]
    bl = mkeval.build(lines)
    # reuse mkeval main logic
    tmp = os.path.join(WORK, 'inst_%s.lean' % name)
    open(tmp, 'w').write(T0)
    subprocess.run([sys.executable, HERE + '/mkeval.py', tmp, ev, drv], check=True)
    if os.path.exists(os.path.join(WORK, 'stream_%s.out' % tag)): os.remove(os.path.join(WORK, 'stream_%s.out' % tag))
    t0 = time.time()
    of = os.path.join(WORK, 'driver_%s.out' % tag)
    cmd = 'source ~/.elan/env; cd %s && lake env lean %s > %s 2>&1' % (LEAN_DIR, ev, of)
    subprocess.run(['bash', '-c', cmd])
    log('driver %.0fs' % (time.time() - t0))
    return open(of).read()

def pack(base, res, part_ms):
    # res: list of (residue, ms). Greedy bins; bin 0 carries ph = 1 and the base cost.
    tot = base + sum(m for _, m in res)
    k = max(1, -(-tot // part_ms))
    bins = [[base, []] for _ in range(k)]
    bins[0][0] = base
    for b in bins[1:]: b[0] = 0
    for r, m in sorted(res, key=lambda x: -x[1]):
        b = min(bins, key=lambda b: b[0]); b[0] += m; b[1].append(r)
    return [sum(1 << r for r in b[1]) for b in bins if b[1] or b is bins[0]]

SO = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'

def split_proof(tagp, Q, z, K, parts_by_t, Lb):
    # returns (defs_and_theorems, term proving the t-case function body)
    out = []; cases = []
    for t in (0, 1):
        P = parts_by_t.get(t)
        if P is None:
            out.append(SO + 'theorem %st%d : chk [] %s %d %d %d FF 1 = false := by decide +kernel\n' % (tagp, t, Q, z, K, t))
            cases.append('  · exact ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact %st%d⟩' % (tagp, t))
        else:
            ms = []
            for i, H in enumerate(P):
                out.append('def %sH%d_%d : ℕ := %s\n' % (tagp, t, i, bignat(H)))
            out.append('def %sM%d : List (ℕ × ℕ) := [%s]\n' % (tagp, t, ', '.join('(%sH%d_%d, %d)' % (tagp, t, i, 1 if i == 0 else 0) for i in range(len(P)))))
            out.append(SO + 'lemma %sM%d_full : mFull %sM%d = true := by decide +kernel\n' % (tagp, t, tagp, t))
            for i in range(len(P)):
                out.append(SO + 'theorem %ss%d_%d : chk [] %s %d %d %d %sH%d_%d %d = false := by decide +kernel\n' % (tagp, t, i, Q, z, K, t, tagp, t, i, 1 if i == 0 else 0))
            c = ['  · exact ⟨%sM%d, %sM%d_full, fun p hp => by' % (tagp, t, tagp, t),
                 '      simp only [%sM%d, List.mem_cons, List.not_mem_nil, or_false] at hp' % (tagp, t),
                 '      rcases hp with rfl' + ' | rfl' * (len(P) - 1)]
            c += ['      · exact %ss%d_%d' % (tagp, t, i) for i in range(len(P))]
            c.append('    ⟩')
            cases.append('\n'.join(c))
    return ''.join(out), cases

def main():
    global WORK
    args = sys.argv[1:]
    name = None; WORK = None
    if '--name' in args: i = args.index('--name'); name = args[i + 1]; del args[i:i + 2]
    witarg = None
    if '--wit' in args: i = args.index('--wit'); witarg = json.loads(open(args[i + 1]).read() if os.path.exists(args[i + 1]) else args[i + 1]); del args[i:i + 2]
    if '--work' in args: i = args.index('--work'); WORK = args[i + 1]; del args[i:i + 2]
    stmt, nm = get_statement(args[0]); outp = args[1]
    name = name or nm or os.path.basename(outp)[:-5]
    WORK = WORK or '/home/ubuntu/pnp_hard/search/workers/onenot/gen_' + name
    os.makedirs(WORK, exist_ok=True)
    n, E, dec = parse_stmt(stmt)
    assert n == 8, 'template needs 8 inputs'
    T = open(TEMPLATE).read()
    enc = encode(n, E)
    log('encoded NN', enc['NN'])
    T0 = instantiate(T, name, enc, n, E, stmt, dec)
    wf = os.path.join(WORK, 'wit.json')
    if not witarg and os.path.exists(wf): witarg = json.load(open(wf))
    if witarg: LAO, wits = len(witarg), [witarg]
    else: LAO, wits = find_witness(n, E, 15)
    if LAO is None: sys.exit('GIVE UP: no AND/OR circuit with at most 15 gates found')
    wit = wits[-1]
    json.dump(wit, open(wf, 'w'))
    caps = [(z, min(restricted_size(n, w, z) for w in wits)) for k in (1, 2, 3) for z in zs(k)]
    main1 = '#eval runLevels %s %s %s %s %d %d' % ('[' + ', '.join('(%d, %d)' % c for c in caps) + ']', zs(3), zs(2), zs(1), HEAVY_MS, SPLIT_MS)
    out = run_driver(T0, name, main1, 'lv')
    rt = {'r3': [], 'r2': [], 'r1': []}; ms = {}; tms = {}; res = {}; base = {}; root = None; proot = None
    def parse(out):
        nonlocal root, proot
        for ln in out.split('\n'):
            w = ln.split()
            if not w: continue
            if w[0] == 'RT': rt[w[1]].append((int(w[2]), int(w[3]))); ms[(w[1], int(w[2]))] = int(w[4])
            elif w[0] == 'T': tms[(w[1], int(w[2]), int(w[3]))] = (w[4] == 'false', int(w[5]))
            elif w[0] == 'BASE': base[(w[1], int(w[2]), int(w[3]))] = int(w[5])
            elif w[0] == 'RES':
                assert w[5] == 'false', ln
                res.setdefault((w[1], int(w[2]), int(w[3])), []).append((int(w[4]), int(w[6])))
            elif w[0] == 'ROOTOK': root = (int(w[1]), w[2] == 'true', int(w[3]))
            elif w[0] == 'PROOT': proot = (int(w[1]), w[2] == 'false', int(w[3]))
    parse(out)
    if 'LEVELSDONE' not in out: sys.exit('driver failed:\n' + out[-3000:])
    log('rt3', rt['r3']); log('rt2', rt['r2']); log('rt1', rt['r1'])
    rtall = rt['r1'] + rt['r2'] + rt['r3']
    fmt0 = lambda L: '[' + ', '.join('(%d, %d)' % p for p in L) + ']'
    out2 = run_driver(T0, name, '#eval runRoot %s %d %d' % (fmt0(rtall), LAO - 1, SPLIT_MS), 'root')
    parse(out2)
    log('root', root, 'proot', proot)
    if root is None or not root[1]: sys.exit('GIVE UP: root bound %d not proved' % (LAO - 1))
    if proot is None or not proot[1]: sys.exit('GIVE UP: no proof that %d gates with one NOT fail' % (LAO - 1))
    # rt block
    fmt = lambda L: '[' + ', '.join('(%d, %d)' % p for p in L) + ']'
    defs = 'def rt3 : List (ℕ × ℕ) := %s\ndef rt2 : List (ℕ × ℕ) := %s\ndef rt1 : List (ℕ × ℕ) := %s\n' % (fmt(rt['r3']), fmt(rt['r2']), fmt(rt['r1']))
    prevQ = {'r3': '[]', 'r2': 'rt3', 'r1': '(rt2 ++ rt3)'}
    prevI = {'r3': 'i0', 'r2': 'i3', 'r1': '(apI i2 i3)'}
    body = 'lemma i0 : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2 := by simp\n'
    for lv in ('r3', 'r2', 'r1'):
        d = lv[1]; ents = rt[lv]
        light = [e for e in ents if ms[(lv, e[0])] < HEAVY_MS or (lv, e[0], 0) not in tms]
        body += 'def rt%sL : List (ℕ × ℕ) := %s\n' % (d, fmt(light))
        body += SO + 'theorem r%s_light : rt%sL.all (fun e => okE [] (pr %s e.1) e) = true := by decide +kernel\n' % (d, d, prevQ[lv])
        body += 'lemma i%s_light : ∀ e ∈ rt%sL, Imp [] e.1 e.2 := okAll r%s_light %s\n' % (d, d, d, prevI[lv])
        hint = '(fun e\' h\' => %s e\' (List.mem_of_mem_filter h\'))' % prevI[lv]
        cases = []
        for z, L in ents:
            if (z, L) in light:
                cases.append('  · exact i%s_light (%d, %d) (by simp [rt%sL])' % (d, z, L, d)); continue
            parts = {}
            for t in (0, 1):
                key = (lv, z, t)
                if key in res and tms[key][1] >= SPLIT_MS:
                    parts[t] = pack(base[key], res[key], PART_MS)
            if not parts:
                body += SO + 'theorem r%s_%d : okE [] (pr %s %d) (%d, %d) = true := by decide +kernel\n' % (d, z, prevQ[lv], z, z, L)
                cases.append('  · exact imp_okE (Or.inl rfl) r%s_%d %s' % (d, z, hint))
            else:
                tp = 'r%sz%d' % (d, z)
                body += SO + 'theorem %sp : pOk %d (pr %s %d) = true := by decide +kernel\n' % (tp, z, prevQ[lv], z)
                dd, cs = split_proof(tp, '(pr %s %d)' % (prevQ[lv], z), z, L - 1, parts, L)
                body += dd
                body += 'lemma i%s : Imp [] %d %d := imp_of (Or.inl rfl) %sp (by norm_num) %s (Or.inr fun t ht => by\n' % (tp, z, L, tp, hint)
                body += '  have : t < 2 := by omega\n  interval_cases t\n' + '\n'.join(cs) + ')\n'
                cases.append('  · exact i%s' % tp)
        body += 'lemma i%s : ∀ e ∈ rt%s, Imp [] e.1 e.2 := by\n' % (d, d)
        body += '  intro e he; simp only [rt%s, List.mem_cons, List.not_mem_nil, or_false] at he\n' % d
        body += '  rcases he with rfl' + ' | rfl' * (len(ents) - 1) + '\n' + '\n'.join(cases) + '\n'
    body += 'lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3\n'
    # root block (Imp [] 0 (LAO-1) and Live (LAO-1) 1 excluded)
    K = LAO - 1
    rb = SO + 'theorem root_p : pOk 0 rt = true := by decide +kernel\n'
    rb += SO + 'theorem root_01 : okT [] rt 0 %d [0, 1] = true := by decide +kernel\n' % K
    rb += 'lemma iroot : Imp [] 0 %d := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n' % K
    rb += '  have h := root_01\n  simp only [okT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true\'] at h\n'
    rb += '  have : t < 2 := by omega\n  interval_cases t\n  · exact one h.1\n  · exact one h.2)\n'
    key = ('root', 0, 1)
    P = pack(base[key], res[key], PART_MS) if key in res else [2 ** MM - 1]
    for i, H in enumerate(P): rb += 'def pH_%d : ℕ := %s\n' % (i, bignat(H))
    rb += 'def pM : List (ℕ × ℕ) := [%s]\n' % ', '.join('(pH_%d, %d)' % (i, 1 if i == 0 else 0) for i in range(len(P)))
    rb += SO + 'lemma pM_full : mFull pM = true := by decide +kernel\n'
    for i in range(len(P)):
        rb += SO + 'theorem proot_s%d : chk [] rt 0 %d 1 pH_%d %d = false := by decide +kernel\n' % (i, K, i, 1 if i == 0 else 0)
    rb += 'lemma iroot_pos {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))\n    (hl : Live Z0 (mz 0) (tz 0) %d 1 S) : False :=\n' % K
    rb += '  imp_of_live (L := %d) (Or.inl rfl) root_p (by norm_num) ir (by omega) le_rfl hS hl iroot\n' % LAO
    rb += '    (Or.inr ⟨pM, pM_full, fun p hp => by\n      simp only [pM, List.mem_cons, List.not_mem_nil, or_false] at hp\n'
    rb += '      rcases hp with rfl' + ' | rfl' * (len(P) - 1) + '\n' + ''.join('      · exact proot_s%d\n' % i for i in range(len(P))) + '    ⟩)\n'
    F = instantiate(T, name, enc, n, E, stmt, dec, rtblock=(defs, body), rootblock=rb, wit=wit, LAO=LAO)
    assert '"' not in F
    open(outp, 'w').write(F)
    log('wrote', outp, 'L_AO', LAO, 'lines', F.count('\n'))

if __name__ == '__main__':
    main()
