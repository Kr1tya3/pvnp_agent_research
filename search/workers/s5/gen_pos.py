#!/usr/bin/env python3
"""gen_pos.py ID out.lean [--stmt-file F] : Lean proof of a positive Side-five step from a program found by ./srch."""
import sys, json, re, os, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify import cyl, run
ID, out = sys.argv[1], sys.argv[2]
if len(sys.argv) > 4 and sys.argv[3] == '--stmt-file': S = open(sys.argv[4]).read().strip()
else: S = json.load(open(f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{ID}.json'))['gap']['statement'].strip()
if S.startswith('¬'): sys.exit('negated statement')
K = int(re.search(r'gs\.length ≤ (\d+)', S).group(1)); T = int(re.search(r'Nat\.testBit (\d+) \(5 \* p\.1\.val \+ p\.2\.val\)', S).group(1))
o = subprocess.run([os.path.join(HERE, 'srch'), str(T), str(K)], capture_output=True, text=True).stdout
NAME = ID.replace('-', '_')
lines = o.splitlines()
V = {}; G = []
if 'CYL' in o:
    sys.exit('target is a cylinder: TODO trivial case')
if 'FOUND' not in o: sys.exit('no program found: statement is false')
for l in lines:
    p = l.split()
    if p[0] == 'V': V[int(p[1])] = (p[2], int(p[3]))
    if p[0] == 'G': G.append((int(p[1]), int(p[2]), int(p[3])))
vals = run(lines); assert vals[-1] == T and len(G) <= K
def mask(x):
    return vals[x] if x >= 0 else cyl(*V[-1 - x])
L = []
L.append('import Mathlib\nimport PEqualNP.Defs\n')
L.append(f'namespace PEqualNP.Outside.{NAME}\n')
L.append('''abbrev Pt := Fin 5 × Fin 5

def mk (M : Nat) : Set Pt := {p | Nat.testBit M (5 * p.1.val + p.2.val) = true}

def F (A : Set (Set Pt)) (g : Set Pt × Set Pt × Bool) : Set (Set Pt) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def A0 : Set (Set Pt) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

theorem up {A : Set (Set Pt)} {x : Set Pt} (g : Set Pt × Set Pt × Bool) (h : x ∈ A) : x ∈ F A g :=
  Or.inl h

theorem g_or {A : Set (Set Pt)} {M N : Nat} (hM : mk M ∈ A) (hN : mk N ∈ A) :
    mk (M ||| N) ∈ F A (mk M, mk N, false) := by
  refine Or.inr ⟨hM, hN, ?_⟩
  ext p; simp [mk, Nat.testBit_or]

theorem g_and {A : Set (Set Pt)} {M N : Nat} (hM : mk M ∈ A) (hN : mk N ∈ A) :
    mk (M &&& N) ∈ F A (mk M, mk N, true) := by
  refine Or.inr ⟨hM, hN, ?_⟩
  ext p; simp [mk, Nat.testBit_and]

theorem row {M s : Nat} (h : ∀ p : Pt, Nat.testBit M (5 * p.1.val + p.2.val) = Nat.testBit s p.1.val) :
    mk M ∈ A0 := by
  refine Or.inl ⟨{i | Nat.testBit s i.val = true}, ?_⟩
  ext p; simp [mk, h p]

theorem col {M s : Nat} (h : ∀ p : Pt, Nat.testBit M (5 * p.1.val + p.2.val) = Nat.testBit s p.2.val) :
    mk M ∈ A0 := by
  refine Or.inr ⟨{i | Nat.testBit s i.val = true}, ?_⟩
  ext p; simp [mk, h p]
''')
# membership proofs: hj : mk(val j) ∈ A_{j+1}; for an input of gate j we need membership in A_j
n = len(G)
for j, (op, a, b) in enumerate(G):
    Ma, Mb = mask(a), mask(b)
L.append(f'def gs : List (Set Pt × Set Pt × Bool) := [' + ', '.join(
    f'(mk {mask(a)}, mk {mask(b)}, {"true" if op else "false"})' for (op, a, b) in G) + ']\n')
# A_j as nested F
def Aterm(j):
    t = 'A0'
    for i in range(j):
        op, a, b = G[i]
        t = f'(F {t} (mk {mask(a)}, mk {mask(b)}, {"true" if op else "false"}))'
    return t
def gtrip(i):
    op, a, b = G[i]; return f'(mk {mask(a)}, mk {mask(b)}, {"true" if op else "false"})'
for j, (op, a, b) in enumerate(G):
    pass
# lemma for each cylinder input
cyls = {}
for (op, a, b) in G:
    for x in (a, b):
        if x < 0: cyls[mask(x)] = V[-1 - x]
for M, (t, s) in cyls.items():
    nm = 'row' if t == 'R' else 'col'
    L.append(f'theorem c{M} : mk {M} ∈ A0 := {nm} (s := {s}) (by decide)\n')
def lift(term, frm, to):
    for i in range(frm, to):
        term = f'(up {gtrip(i)} {term})'
    return term
for j, (op, a, b) in enumerate(G):
    def inp(x):
        if x < 0: return lift(f'c{mask(x)}', 0, j)
        return lift(f'h{x}', x + 1, j)
    lem = 'g_and' if op else 'g_or'
    L.append(f'theorem h{j} : mk {vals[j]} ∈ {Aterm(j + 1)} :=\n  {lem} {inp(a)} {inp(b)}\n')
L.append(f'theorem key : mk {T} ∈ gs.foldl F A0 := h{n - 1}\n')
L.append(f'end PEqualNP.Outside.{NAME}\n')
L.append(f'theorem PEqualNP.Outside.{NAME} : {S} := by\n  exact ⟨PEqualNP.Outside.{NAME}.gs, by decide, PEqualNP.Outside.{NAME}.key⟩\n')
txt = '\n'.join(L)
assert '"' not in txt
open(out, 'w').write(txt); print('wrote', out, len(G), 'gates')
