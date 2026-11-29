#!/usr/bin/env python3
"""parse_rep.py STATEMENT : print 'a b mask k kind' for a representation witness step, or nothing.
kind FULL: ∃ C, FanInTwo C ∧ C.size ≤ k ∧ Represents (fun ... ) C ; kind MON: RepSizeAtMost (fun ...) k"""
import re, sys
def _list_to_mask(s):
    """rewrite a row-list graph (fun (u : Fin a) (v : Fin b) => (([r0, ...] : List ℕ).getD u.val 0).testBit v.val)
    as the equivalent mask form, for parsing only (proof files copy the desk's statement verbatim)"""
    def rep(m):
        a, b, rows = int(m.group(1)), int(m.group(2)), [int(x) for x in m.group(3).split(',')]
        M = sum(((rows[u] if u < len(rows) else 0) & ((1 << b) - 1)) << (b * u) for u in range(a))
        return f'(fun (u : Fin {a}) (v : Fin {b}) => ({M} : ℕ).testBit ({b} * u.val + v.val))'
    return re.sub(LISTF, rep, s)

def parse(s):
    s = _list_to_mask(s.strip())
    t = re.fullmatch(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.(FanInTwo|Monotone2) C ∧ C\.size ≤ (\d+) ∧ ∀ i j : Fin (\d+), C\.eval \(List\.ofFn fun k : Fin (\d+) => decide \(k = i ∨ k = j\)\) = \((\d+) : ℕ\)\.testBit \((\d+) \* min i\.val j\.val \+ max i\.val j\.val\)', s)
    if t:
        cls, k, n, n2, M, w = t.groups()
        if n == n2 == w and int(n) <= 16: return f"{n} {n} {M} {k} " + ('TWOLIT' if cls == 'FanInTwo' else 'TWOLITM')
        return None
    F = r'\(fun (?:u v : Fin (\d+)|\(u : Fin (\d+)\) \(v : Fin (\d+)\)) => \((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\)'
    F2 = r'\(fun \((\w+) : Fin (\d+)\) \((\w+) : Fin (\d+)\) => Nat\.testBit (\d+) \((\d+) \* (\w+)\.val \+ (\w+)\.val\)\)'
    m = re.fullmatch(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.(Monotone2|FanInTwo) C ∧ PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack (\d+) C ∧ C\.size ≤ (\d+) ∧ PEqualNP\.Represents\.Represents ' + F2 + r' C', ' '.join(s.split()))
    if m:   # monotone witness with the read-back (earlier wires only) condition: kind MONRB
        cls, nrb, k, x, a, y, b, M, w, x2, y2 = m.groups()
        if x2 != x or y2 != y: return None
        a, b = int(a), int(b)
        if int(w) != b or int(nrb) != a + b or a * b > 64 or a + b > 16: return None
        return f"{a} {b} {M} {k} " + ("MONRB" if cls == "Monotone2" else "FULLRB")
    m = re.fullmatch(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ PEqualNP\.Represents\.Represents ' + F + r' C', s)
    kind = 'FULL'
    if m: k, g = m.group(1), m.groups()[1:]
    else:
        m = re.fullmatch(r'PEqualNP\.Represents\.RepSizeAtMost ' + F + r' (\d+)', s); kind = 'MON'
        if not m: return None
        g, k = m.groups()[:5], m.group(6)
    sq, a, b, M, w = g
    a, b = (int(sq), int(sq)) if sq else (int(a), int(b))
    if int(w) != b or a * b > 64 or a + b > 16: return None
    return f"{a} {b} {M} {k} {kind}"

LISTF = r'\(fun \(u : Fin (\d+)\) \(v : Fin (\d+)\) => \(\(\[([0-9, ]+)\] : List ℕ\)\.getD u\.val 0\)\.testBit v\.val\)'
def parse_notq(s):
    """'a b mask k NOTQ<q>' for  ∃ C, FanInTwo C ∧ C.size ≤ k ∧ NotBracket.notCount C ≤ q ∧ Represents (row-list or mask graph) C"""
    s = s.strip()
    m = re.fullmatch(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ PEqualNP\.NotBracket\.notCount C ≤ (\d+) ∧ PEqualNP\.Represents\.Represents (.*) C', s)
    if not m: return None
    k, q, g = m.groups()
    l = re.fullmatch(LISTF, g)
    if l:
        a, b, rows = int(l.group(1)), int(l.group(2)), [int(x) for x in l.group(3).split(',')]
        M = sum(((rows[u] if u < len(rows) else 0) & ((1 << b) - 1)) << (b * u) for u in range(a))
    else:
        r = parse('PEqualNP.Represents.RepSizeAtMost ' + g + ' 1')
        if not r: return None
        a, b, M = map(int, r.split()[:3])
    if a * b > 64 or a + b > 16: return None
    return f"{a} {b} {M} {k} NOTQ{q}"

def parse_neg(s):
    """'a b mask k' for  ¬ (RepSizeAtMost (fun ...) k)  (AND/OR representation ruled out), else None"""
    s = s.strip()
    if not s.startswith('¬'): return None
    s = s[1:].strip()
    if s.startswith('(') and s.endswith(')'): s = s[1:-1].strip()
    r = parse(s)
    if not r or not r.endswith(' MON'): return None
    return r[:-4]

if __name__ == '__main__':
    if sys.argv[1] == '--neg':
        r = parse_neg(sys.argv[2])
        if r: print(r)
        sys.exit(0)
    r = parse(sys.argv[1]) or parse_notq(sys.argv[1])
    if r: print(r)
