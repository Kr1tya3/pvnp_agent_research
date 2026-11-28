# Faithful Python model of the kernel search in the L_meta_45062 template (chk and friends).
import sys
sys.setrecursionlimit(1000000)

class W:
    __slots__ = ('s', 'a', 'b', 'c', 'r')
    def __init__(s_, s, a, b, c, r): s_.s, s_.a, s_.b, s_.c, s_.r = s, a, b, c, r

class X:
    __slots__ = ('w', 's', 'q', 'u')
    def __init__(s_, w, s, q, u): s_.w, s_.s, s_.q, s_.u = w, s, q, u

def sub(a, b): return a - b if a > b else 0

class Env:
    def __init__(self, NN, AA, HX, HY, rawP, TG, cut, MM=35):
        self.NN, self.AA, self.HX, self.HY, self.rawP, self.TG, self.cut, self.MM = NN, AA, HX, HY, rawP, TG, cut, MM
        self.FULL = (1 << NN) - 1
        self.FPM = (1 << 64) - 1
        self.FF = (1 << MM) - 1

    # ---------------- masks
    def kz(self, Z):
        x = 0
        for i in range(12):
            if Z >> i & 1: x |= self.cut[i]
        return x
    def lz(self, Z): return self.AA & (self.kz(Z) ^ self.FULL)
    def fz(self, Z): return self.FPM & (self.kz(Z) ^ self.FULL)
    def mz(self, Z):
        l = self.lz(Z); return l | self.fz(Z) | (l << self.NN)
    def tz(self, Z): return self.TG & self.mz(Z)

    def term(self, v): return True
    def fuel0(self): return True

    # ---------------- core
    def sp(self, d, l, s):
        return (s ^ ((s >> self.NN) & l)) & (l if d else (s & l))
    def cov(self, d, l, v):
        r = 0
        for w in v: r |= self.sp(d, l, w.s)
        return r
    def twice(self, d, l, v):
        r = 0; n = len(v)
        for i in range(n):
            c = 0
            for w in v[i+1:]: c |= self.sp(d, l, w.s)
            r |= self.sp(d, l, v[i].s) & c
        return r
    def hit(self, f, e):
        fe = f & e
        return (fe & self.HX) != 0 and (fe & self.HY) != 0
    def hits(self, f, m):
        for e in m:
            if self.hit(f, e): return True
        return False
    def flag(self, d, l, o, w): return (self.sp(d, l, w.s) & o) + self.AA
    def rect(self, d, l, o, v, m):
        # List.rec over v with accumulator m
        for w in v:
            fl = self.flag(d, l, o, w)
            if self.hits(fl, m): return True
            m = [fl] + m
        return False
    def join(self, k, f, cs, S, O, R):
        # recursion over cs
        if not cs: return k([(S, O)] + R)
        c, rest = cs[0], cs[1:]
        if self.hits(f, c[0]):
            if self.hits(f, c[1]): return True
            return self.join(k, f, rest, c[1] + S, c[0] + O, R)
        else:
            if self.hits(f, c[1]): return self.join(k, f, rest, c[0] + S, c[1] + O, R)
            return self.join(k, f, rest, S, O, [c] + R)
    def bip(self, l, o, v, cs):
        if not v: return False
        f = self.flag(False, l, o, v[0])
        return self.join(lambda cs2: self.bip(l, o, v[1:], cs2), f, cs, [f], [], [])
    def anyE(self, m):
        for i in range(len(m)):
            if self.hits(m[i], m[i+1:]): return True
        return False
    def rmF(self, f, m): return [e for e in m if not self.hit(f, e)]
    def star(self, m):
        for i in range(len(m)):
            f, t = m[i], m[i+1:]
            if self.hits(f, t):
                if not self.anyE(t): return True
                r = self.rmF(f, t)
                if self.hits(f, r): return False
                return not self.anyE(r)
        return True
    def flk(self, l, o, v, k): return k([self.flag(False, l, o, w) for w in v])
    def mkX(self, d, l, o, v):
        N = self.NN
        return [X(w, w.s, w.s >> N, self.sp(d, l, w.s) & o) for w in v]
    @staticmethod
    def rm(x, y, v, h): return h([w for w in v if w.s != x and w.s != y])
    @staticmethod
    def ins(o, v, h):
        for i, w in enumerate(v):
            if w.s <= o.s:
                if o.s == w.s: return False
                return h(v[:i] + [o] + v[i:])
        return h(v + [o])
    @staticmethod
    def child(f, g, mk, z):
        if (z & g) == g: return mk(lambda vv: f(z, vv))
        return False
    def put(self, m, s, x, y, v, h):
        if s == 0: return False
        if s == m: return False
        return self.ins(W(s, x, y, x | y, 0), v, h)
    def kids(self, c, e, n, z, x, y, a, c_, oa, oc, mk):
        rm = self.rm
        if oa and oc and c(lambda h: mk(lambda r: rm(a, c_, r, h)), z): return True
        if n + 1 <= e:
            if oc and c(lambda h: mk(lambda r: rm(c_, c_, r, h)), sub(z, x)): return True
            if oa and c(lambda h: mk(lambda r: rm(a, a, r, h)), sub(z, y)): return True
        if n + 2 <= e:
            return c(mk, sub(sub(z, x), y))
        return False
    def mid(self, f, m, g, e, n, z, v, a, c, da, dc, s, x, y):
        z2 = sub(z + (a.c & c.c), x | y)
        if (z2 & g) != g: return False
        ch = lambda mk, zz: self.child(f, g, mk, zz)
        return self.kids(ch, e, n, z2, a.c, c.c, a.s, c.s, da == 0, dc == 0,
                         lambda h: self.put(m, s, x, y, v, h))
    @staticmethod
    def pair(h, A, C):
        a, s, q, u = A.w, A.s, A.q, A.u
        c, s_, q_, u_ = C.w, C.s, C.q, C.u
        if h(a, c, (u & s_) ^ u, (u_ & s) ^ u_, s & s_, a.a | c.a, a.b & c.b): return True
        return h(a, c, u & q_, u_ & q, s | s_, a.a & c.a, a.b | c.b)
    @staticmethod
    def scan(p, xs):
        for c in xs:
            if p(c): return True
        return False
    def pairs(self, h, xs):
        for i in range(len(xs)):
            a = xs[i]
            for c in xs[i+1:]:
                if h(a, c): return True
        return False
    def pairsP(self, q, h, xs):
        for a in xs:
            if a.s == q:
                for c in xs:
                    if c.s != q and h(a, c): return True
        return False
    def pairsQ(self, q, q_, h, xs):
        for a in xs:
            if a.s == q:
                for c in xs:
                    if c.s == q_ and h(a, c): return True
        return False
    @staticmethod
    def fr(xs): return [a for a in xs if a.w.r == 0]
    @staticmethod
    def fs(xs): return [a for a in xs if a.w.r != 0]
    def pairsN(self, h, xs):
        frx = self.fr(xs)
        if self.pairs(h, frx): return True
        fsx = self.fs(xs)
        for a in frx:
            for c in fsx:
                if h(a, c): return True
        return False
    def pairsS(self, h, xs): return self.pairs(h, self.fs(xs))
    def nots(self, f, m, g, e, n, z, q, v, r):
        for a in r:
            if a.s + 1 == q: continue
            s = a.s ^ m
            z1 = sub(z, a.c)
            def cb(v2, s=s, z1=z1, a=a):
                if n <= e and self.child(lambda zz, vv: f(s, zz, vv), g, lambda h: self.rm(a.s, a.s, v2, h), z1): return True
                if n + 1 <= e and self.child(lambda zz, vv: f(s, zz, vv), g, lambda h: h(v2), sub(z1, a.c)): return True
                return False
            if self.ins(W(s, a.b, a.a, a.c, 0), v, cb): return True
        return False
    def wst(self, d, l, v): return l ^ self.twice(d, l, v)
    def node(self, f, d, l, m, g, e, n, z, v, go):
        h = lambda a, c, da, dc, s, x, y: self.mid(f, m, g, e, sub(n, 1), z, v, a, c, da, dc, s, x, y)
        xs = self.mkX(d, l, self.wst(d, l, v), v)
        if n <= e:
            if n + 1 <= e:
                hh = h
            else:
                hh = lambda a, c, da, dc, s, x, y: (da * dc) == 0 and h(a, c, da, dc, s, x, y)
        else:
            hh = lambda a, c, da, dc, s, x, y: (da | dc) == 0 and h(a, c, da, dc, s, x, y)
        return go(lambda A, C: self.pair(hh, A, C), xs)
    @staticmethod
    def prd(t, h): return False if t == 0 else h(t - 1)
    def cv(self, d, l, v, b):
        # b is a thunk
        if d: return b()
        if self.cov(d, l, v) == l: return b()
        return False
    def tstCore(self, d, l, e, v, F):
        n = len(v)
        if n == e:
            if self.rect(d, l, self.wst(d, l, v), v, []): return False
            return F(0)
        if n + 1 == e:
            o = self.wst(d, l, v)
            if self.bip(l, o, v, []): return False
            if self.flk(l, o, v, self.star): return F(0)
            return F(1)
        return F(0)
    def tst(self, d, l, e, v, F):
        if self.cov(d, l, v) != l: return False
        return self.tstCore(d, l, e, v, F)
    def mv(self, F, l, m, g, k, t, z, v, y):
        n = len(v)
        if self.node(F(sub(k, 1), t), t > 0, l, m, g, sub(sub(k, t), y), n, z, v, self.pairsN): return True
        def lvl1(s):
            def cb1(q, z, v):
                def inner(y):
                    if self.node(F(sub(k, 2), s), s > 0, l, m, g, sub(sub(sub(k, 1), s), y), len(v), z, v,
                                 lambda h, xs: self.pairsP(q, h, xs)): return True
                    def lvl2(s2):
                        def cb2(q_, z, v):
                            return self.cv(s2 > 0, l, v, lambda: self.tst(s2 > 0, l, sub(sub(k, 1), s2), v, lambda y2:
                                self.node(F(sub(k, 3), s2), s2 > 0, l, m, g, sub(sub(sub(k, 2), s2), y2), len(v), z, v,
                                          lambda h, xs: self.pairsQ(q, q_, h, xs))))
                        return self.nots(cb2, m, g, sub(sub(sub(k, 1), s2), y), len(v), z, q + 1, v, v)
                    return self.prd(s, lvl2)
                return self.cv(s > 0, l, v, lambda: self.tst(s > 0, l, sub(k, s), v, inner))
            return self.nots(cb1, m, g, sub(sub(k, s), y), n, z, 0, v, v)
        return self.prd(t, lvl1)
    def look(self, l, m, g, fuel):
        def fn(k, t, z, v, fuel=fuel):
            if fuel == 0: return self.fuel0()
            if len(v) <= 1: return self.term(v)
            ih = self.look(l, m, g, fuel - 1)
            return self.tst(t > 0, l, sub(k + 1, t), v, lambda y: self.mv(lambda a, b: (lambda z, v: ih(a, b, z, v)), l, m, g, k, t, z, v, y))
        return fn
    def Fcurry(self, fn):
        return lambda a, b: (lambda z, v: fn(a, b, z, v))
    def look1(self, l, m, g, K, fuel):
        def fn(k, t, z, v):
            if fuel == 0: return self.fuel0()
            if len(v) <= 1: return self.term(v)
            ih = self.look1(l, m, g, K, fuel - 1)
            def F(y):
                if self.node(lambda z2, v2: ih(sub(k, 1), t, z2, v2), t > 0, l, m, g, sub(sub(k, t), y), len(v), z, v, self.pairsS): return True
                return self.mv(self.Fcurry(self.look(l, m, g, K)), l, m, g, k, t, z, v, y)
            return self.tst(t > 0, l, sub(k + 1, t), v, F)
        return fn
    # ---------------- chk level
    @staticmethod
    def pL(L):
        r = 0
        for d in reversed(L): r = (r << 5) + d
        return r
    def mkW(self, P, s):
        a = self.pL([1 if (s & n) == 0 else 0 for n in P])
        b = self.pL([1 if (s & n) == n else 0 for n in P])
        return W(s, a, b, a | b, 3)
    @staticmethod
    def addS(o, v):
        for i, w in enumerate(v):
            if w.s <= o.s:
                if o.s == w.s: return v
                return v[:i] + [o] + v[i:]
        return v + [o]
    def avl(self, P, m, L):
        acc = []
        for w in reversed(L):
            x = w & m
            if x == 0 or x == m: continue
            acc = self.addS(self.mkW(P, x), acc)
        return acc
    def anySub(self, d, l, v, c, h):
        if not v: return h([])
        w, t = v[0], v[1:]
        if self.anySub(d, l, t, c | self.sp(d, l, w.s), lambda r: h([w] + r)): return True
        if (c | self.cov(d, l, t)) == l: return self.anySub(d, l, t, c, h)
        return False
    def hb(self, H, x): return (H >> (x % self.MM)) & 1 == 1
    def pairsC(self, H, h, xs):
        for i in range(len(xs)):
            a = xs[i]
            for x in xs[i+1:]:
                if self.hb(H, a.s + x.s) and h(a, x): return True
        return False
    def topC(self, l, m, g, K, H, ph, k, t, z, v):
        if len(v) <= 1: return self.term(v)
        lk1 = self.look1(l, m, g, K, K)
        def F(y):
            if self.node(lambda z2, v2: lk1(sub(k, 1), t, z2, v2), t > 0, l, m, g, sub(sub(k, t), y), len(v), z, v,
                         lambda h, xs: self.pairsC(H, h, self.fs(xs))): return True
            if ph == 1: return self.mv(self.Fcurry(self.look(l, m, g, K)), l, m, g, k, t, z, v, y)
            return False
        return self.tst(t > 0, l, sub(k + 1, t), v, F)
    @staticmethod
    def hasP(p, v): return p == 0 or any(w.s == p for w in v)
    def startv(self, l, m, g, B, K, t, p, H, ph, v):
        if not self.hasP(p, v): return False
        if not (len(v) <= sub(K + 1, t)): return False
        sc = sum(w.c for w in v)
        return self.child(lambda z, r: self.topC(l, m, g, K, H, ph, K, t, z, r), g, lambda h: h(v), sub(B, sc))
    def chk(self, Q, Z, K, t, H, ph):
        l, m = self.lz(Z), self.mz(Z)
        P = [self.mz(e[0]) for e in Q]
        g = self.pL([16] * len(Q))
        B = self.pL([16 + sub(K, e[1]) for e in Q])
        v = self.avl(P, m, self.rawP)
        return self.anySub(t > 0, l, v, 0, lambda r: self.startv(l, m, g, B, K, t, 0, H, ph, r))
    def pOk(self, Z, Q):
        tz, mz = self.tz(Z), self.mz(Z)
        if tz == 0 or tz == mz: return False
        for e in Q:
            me = self.mz(e[0])
            if (me & mz) != me: return False
            te = self.tz(e[0])
            if te == 0 or te == me: return False
        return True
    @staticmethod
    def pr(T, Z): return [e for e in T if (Z & e[0]) == Z and Z != e[0]]
    def okE(self, Q, e, ts=None):
        Z, L = e
        if not self.pOk(Z, Q): return False
        if L > 15: return False
        if any(L <= x[1] for x in Q): return True
        for t in range(L):
            if self.chk(Q, Z, L - 1, t, self.FF, 1): return False
        return True


class WitEnv(Env):
    """same search, used to look for a real monotone circuit: accepts only a final state whose wire is the target
    on the 64 table points, records the gates on the path"""
    def __init__(self, *a, **k):
        super().__init__(*a, **k); self.stack = []; self.found = None; self.T64 = self.TG & self.FPM
    def term(self, v):
        if self.found is None and len(v) == 1 and (v[0].s & self.FPM) == self.T64:
            self.found = list(self.stack); return True
        return False
    def fuel0(self): return False
    def mid(self, f, m, g, e, n, z, v, a, c, da, dc, s, x, y):
        self.stack.append(('and' if s == (a.s & c.s) else 'or', a.s, c.s, s))
        try: return Env.mid(self, f, m, g, e, n, z, v, a, c, da, dc, s, x, y)
        finally: self.stack.pop()
