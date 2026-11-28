# Build the encoding data (NN, AA, HX, HY, rawP, TG, segsX, segsY, cutMasks) for a monotone 6-input table T.
def build(T):
    f = lambda x: T >> x & 1
    mins = [x for x in range(64) if f(x) and all(not f(x & ~(1 << i)) for i in range(6) if x >> i & 1)]
    maxs = [y for y in range(64) if not f(y) and all(f(y | (1 << i)) for i in range(6) if not y >> i & 1)]
    P = set((x, y) for x in mins for y in maxs + [0])
    P |= set((x, x & ~(1 << i)) for x in range(64) for i in range(6) if x >> i & 1 and f(x) and not f(x & ~(1 << i)))
    pos = 64; seps = [63]; pairpos = []   # (position, x, y)
    for x in sorted(set(p[0] for p in P)):
        for y in sorted(p[1] for p in P if p[0] == x):
            pairpos.append((pos, x, y)); pos += 1
        seps.append(pos); pos += 1
    nx = len(seps)
    for y in sorted(set(p[1] for p in P)):
        for x in sorted(p[0] for p in P if p[1] == y):
            pairpos.append((pos, x, y)); pos += 1
        seps.append(pos); pos += 1
    NN = pos
    sX, sY = seps[:nx], seps[nx - 1:]
    segsX = list(zip(sX[:-1], sX[1:])); segsY = list(zip(sY[:-1], sY[1:]))
    AA = sum(1 << p for p, _, _ in pairpos)
    HX = sum(1 << p for p in sX[1:]); HY = sum(1 << p for p in sY[1:])
    rawP = []
    for i in range(6):
        w = sum(1 << p for p in range(64) if p >> i & 1)
        for p, x, y in pairpos:
            if x >> i & 1: w |= 1 << p
            if y >> i & 1: w |= 1 << (NN + p)
        rawP.append(w)
    TG = T | AA
    cut = []
    for j in range(12):
        v, lit = j % 6, (1 if j < 6 else 0)
        c = sum(1 << p for p in range(64) if (p >> v & 1) == lit)
        for p, x, y in pairpos + [(q, 0, 0) for q in seps[1:]]:
            if (x >> v & 1) == lit or (y >> v & 1) == lit: c |= 1 << p
        cut.append(c)
    return dict(NN=NN, AA=AA, HX=HX, HY=HY, rawP=rawP, TG=TG, segsX=segsX, segsY=segsY, cut=cut, mins=mins, maxs=maxs)

if __name__ == '__main__':
    import sys
    from parse import load
    for fn in sys.argv[1:]:
        d = load(fn); T = d['bigNat_9'] & ((1 << 64) - 1); b = build(T)
        ok = dict(NN=b['NN'] == d['NN'], AA=b['AA'] == d['bigNat_0'], HX=b['HX'] == d['bigNat_1'], HY=b['HY'] == d['bigNat_2'],
                  raw=b['rawP'] == [d['bigNat_%d' % i] for i in range(3, 9)], TG=b['TG'] == d['bigNat_9'],
                  segs=(b['segsX'], b['segsY']) == (d['segsX'], d['segsY']), cut=b['cut'] == d['cut'])
        print(fn, ok)
