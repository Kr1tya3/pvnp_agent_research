#!/usr/bin/env python3
"""Generate a proof of  ¬ RepSizeAtMost (graph on Fin a × Fin b) k  from the merged L_meta_25632 template
(live-set search checked by decide +kernel; only the instance data changes).
Usage: gen_neg.py NAME a b M k STATEMENT out.lean
  graph u v = M.testBit (b*u + v); STATEMENT is the desk's statement, copied verbatim into the theorem."""
import sys, re

NAME, a, b, M, k, STATEMENT, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6], sys.argv[7]
g = lambda u, v: (M >> (b * u + v)) & 1
E = [(u, v) for u in range(a) for v in range(b) if g(u, v)]
N = [(u, v) for u in range(a) for v in range(b) if not g(u, v)]
assert E and N, 'graph must have an edge and a non-edge'
# 128 (true cell, false cell) pairs, as the merged instances choose them: first every pair sharing a vertex
# (hardest to separate, so the search prunes most), then the other pairs; repeated cyclically up to 128
share = [(e, f) for e in E for f in N if e[0] == f[0] or e[1] == f[1]]
other = [(e, f) for e in E for f in N if not (e[0] == f[0] or e[1] == f[1])]
P = (share + other)[:128]
P = [P[i % len(P)] for i in range(128)]
cells = [e for e, f in P] + [f for e, f in P]


def bignat(x, width=256):
    """the template's spelling: nested Nat.lor/Nat.shiftLeft over 64-bit chunks, most significant first"""
    chunks = [(x >> (64 * i)) & (2 ** 64 - 1) for i in range(width // 64)][::-1]
    while len(chunks) > 1 and chunks[0] == 0 and False:
        chunks.pop(0)
    e = f'0x{chunks[0]:x}'
    for c in chunks[1:]:
        e = f'Nat.lor (Nat.shiftLeft ({e}) 64) 0x{c:x}'
    return e


words = []
for x in range(a):
    words.append(sum(1 << j for j, (u, v) in enumerate(cells) if u == x))
for y in range(b):
    words.append(sum(1 << j for j, (u, v) in enumerate(cells) if v == y))

src = open('/home/ubuntu/pnp_hard/search/neg/t25632.lean').read()
src = src.replace('L_meta_25632', NAME)
# vertex words: drop the template's bigNat_2.., insert ours
src = re.sub(r'(def bigNat_(?:[2-9]|[1-9]\d+) : Nat := .*\n)+', ''.join(f'def bigNat_{i + 2} : Nat := {bignat(w)}\n' for i, w in enumerate(words)), src, count=1)
src = re.sub(r'def inputs : List W := \[[^\]]*\]', 'def inputs : List W := [' + ', '.join(f'bigNat_{i + 2}' for i in range(len(words))) + ']', src)
src = re.sub(r'def cellU : List ℕ := \[[^\]]*\]', 'def cellU : List ℕ := [' + ', '.join(str(u) for u, v in cells) + ']', src)
src = re.sub(r'def cellV : List ℕ := \[[^\]]*\]', 'def cellV : List ℕ := [' + ', '.join(str(v) for u, v in cells) + ']', src)
src = src.replace('def uOf (k : Fin 256) : Fin 3 := Fin.ofNat 3', f'def uOf (k : Fin 256) : Fin {a} := Fin.ofNat {a}')
src = src.replace('def vOf (k : Fin 256) : Fin 6 := Fin.ofNat 6', f'def vOf (k : Fin 256) : Fin {b} := Fin.ofNat {b}')
src = src.replace('def graph : Fin 3 → Fin 6 → Bool := (fun (u : Fin 3) (v : Fin 6) => (5046 : ℕ).testBit (6 * u.val + v.val))',
                  f'def graph : Fin {a} → Fin {b} → Bool := (fun (u : Fin {a}) (v : Fin {b}) => ({M} : ℕ).testBit ({b} * u.val + v.val))')
src = src.replace('-- No build of 8 steps', f'-- No build of {k} steps')
src = src.replace('(rootsN (7 + 1) (inputs.map', f'(rootsN ({k - 1} + 1) (inputs.map')
src = src.replace('theorem kids_ok : (allKids 7 (inputs.map BitVec.toNat)).all (dead 7)', f'theorem kids_ok : (allKids {k - 1} (inputs.map BitVec.toNat)).all (dead {k - 1})')
src = src.replace('theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 8 :=\n  no_rep 8 (refute 7 inputs',
                  f'theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph {k} :=\n  no_rep {k} (refute {k - 1} inputs')
src = re.sub(r'theorem PEqualNP\.Outside\.' + NAME + r' : .*:=\n', f'theorem PEqualNP.Outside.{NAME} : {STATEMENT} :=\n', src)
for bad in ['5046', 'Fin 3 ', 'graph 8', 'allKids 7', '(7 + 1)']:
    assert bad not in src or (bad == '5046' and M == 5046) or (bad == 'Fin 3 ' and a == 3) or (bad in ('graph 8',) and k == 8) \
        or (bad in ('allKids 7', '(7 + 1)') and k == 8), f'template residue: {bad}'
open(out, 'w').write(src)
print('wrote', out, 'a', a, 'b', b, 'M', M, 'k', k, 'edges', len(E))
