# witness from the kernel-search model: run chk(K = k, t = 0) with WitEnv and turn the recorded path into a circuit
import sys, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/table2')
from t2b_emu import WitEnv
from t2b_wit import sim, XV
FPM = (1 << 64) - 1


def kwit(enc, rt, k, T):
    E = WitEnv(enc['NN'], enc['AA'], enc['HX'], enc['HY'], enc['rawP'], enc['TG'], enc['cut'])
    r = E.chk(rt, 0, k, 0, E.FF, 1)
    if not E.found: return None
    idx = {x: i for i, x in enumerate(XV)}; circ = []
    for o, a, c, s in E.found:
        a, c, s = a & FPM, c & FPM, s & FPM
        if s in idx: continue
        circ.append((o, (idx[a], idx[c]))); idx[s] = 5 + len(circ)
    w = sim(circ)
    if T not in w: return None
    from t2b_wit import prune
    return prune(circ, T)


if __name__ == '__main__':
    from t2b_enc import build
    from gen_t2b import rows
    from t2b_emu import Env
    T = int(sys.argv[1]); k = int(sys.argv[2])
    enc = build(T); E = Env(enc['NN'], enc['AA'], enc['HX'], enc['HY'], enc['rawP'], enc['TG'], enc['cut'])
    R = rows(E); rt = [e for e in R[1] + R[2] + R[3] if e[1] >= 6]
    t0 = time.time(); c = kwit(enc, rt, k, T); print(len(c) if c else None, c, round(time.time() - t0, 1))


def permT(T, p):
    r = 0
    for x in range(64):
        if T >> x & 1: r |= 1 << sum(((x >> i) & 1) << p[i] for i in range(6))
    return r


def kwit_perm(T, k, p):
    """witness for T found by the search on the input-permuted table (input i of T is input p[i] of U)"""
    from t2b_enc import build
    from t2b_emu import Env
    from gen_t2b import rows
    U = permT(T, p); enc = build(U)
    E = Env(enc['NN'], enc['AA'], enc['HX'], enc['HY'], enc['rawP'], enc['TG'], enc['cut'])
    R = rows(E); rt = [e for e in R[1] + R[2] + R[3] if e[1] >= 6]
    c = kwit(enc, rt, k, U)
    if c is None: return None
    inv = {p[i]: i for i in range(6)}
    ren = lambda w: inv[w] if w < 6 else w
    c = [(o, (ren(a), ren(b))) for o, (a, b) in c]
    return c if sim(c)[-1] == T else None
