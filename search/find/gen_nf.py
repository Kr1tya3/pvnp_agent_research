#!/usr/bin/env python3
"""gen_nf.py ID STATEMENT n GATES_JSON out.lean : proof of a normal-form witness statement
  ∃ C, FanInTwo C ∧ C.size ≤ k ∧ (∀ x, C.eval (List.ofFn x) = f x) ∧ C.output + 1 = n + C.size ∧
       (gate shapes) ∧ (every gate wire non-constant and different from each earlier wire) ∧
       (every gate but the last is read later) ∧ C.gates.head? = some g0 ∧ C.gates.tail.head? = some g1
GATES_JSON [[op, [wires]]...]; binary inputs are written ascending. Witness inputs for the distinctness clause are
computed here and written out, so the kernel never enumerates functions Fin n → Bool."""
import sys, json
ID, S, n, G, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), json.loads(sys.argv[4]), sys.argv[5]
G = [(o, sorted(ins)) for o, ins in G]
NAME = ID.replace('-', '_'); ns = f'PEqualNP.Outside.{NAME}'


def wires(x):
    w = list(x)
    for o, ins in G:
        a = [w[i] for i in ins]
        w.append({'and': lambda: a[0] & a[1], 'or': lambda: a[0] | a[1], 'not': lambda: 1 - a[0]}[o]())
    return w


X = [[(r >> i) & 1 for i in range(n)] for r in range(1 << n)]
W = [wires(x) for x in X]
vec = lambda x: '![' + ', '.join('true' if b else 'false' for b in x) + ']'
gl = ', '.join(f'⟨GateOp.{o}, [{", ".join(map(str, ins))}]⟩' for o, ins in G)
shape, dist = [], []
for j, (o, ins) in enumerate(G):
    if o == 'not':
        shape.append(f'  · exact Or.inl ⟨rfl, {ins[0]}, by decide, rfl⟩')
    else:
        shape.append(f'  · exact Or.inr ⟨{"Or.inl" if o == "and" else "Or.inr"} rfl, {ins[0]}, {ins[1]}, by decide, by decide, rfl⟩')
    wj = n + j
    one = next(r for r in range(1 << n) if W[r][wj]); zero = next(r for r in range(1 << n) if not W[r][wj])
    cases = []
    for k in range(wj):
        r = next(r for r in range(1 << n) if W[r][wj] != W[r][k])
        cases.append(f'      · exact ⟨{vec(X[r])}, by decide⟩')
    dist.append(f'''  · refine ⟨⟨{vec(X[one])}, {vec(X[zero])}, by decide⟩, ?_⟩
    intro k hk
    simp only [Fin.isValue] at hk
    interval_cases k
''' + '\n'.join(cases))
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := {{ gates := [{gl}], output := {n + len(G) - 1} }}

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(G))} <;> simp

theorem shapes : ∀ j : Fin c1.gates.length,
    ((c1.gates.get j).op = GateOp.not ∧ ∃ a, a < {n} + j.val ∧ (c1.gates.get j).inputs = [a]) ∨
    (((c1.gates.get j).op = GateOp.and ∨ (c1.gates.get j).op = GateOp.or) ∧
      ∃ a b, a < b ∧ b < {n} + j.val ∧ (c1.gates.get j).inputs = [a, b]) := by
  intro j
  fin_cases j
{chr(10).join(shape)}

theorem distinct : ∀ j : Fin c1.gates.length,
    (∃ x y : Fin {n} → Bool, (c1.wires (List.ofFn x)).getD ({n} + j.val) false ≠ (c1.wires (List.ofFn y)).getD ({n} + j.val) false) ∧
    ∀ k, k < {n} + j.val → ∃ x : Fin {n} → Bool,
      (c1.wires (List.ofFn x)).getD ({n} + j.val) false ≠ (c1.wires (List.ofFn x)).getD k false := by
  intro j
  fin_cases j
{chr(10).join(dist)}

end {ns}

theorem {ns} : {S} :=
  ⟨{ns}.c1, {ns}.f1, by decide, by decide +kernel, by decide, {ns}.shapes, {ns}.distinct,
    by decide, rfl, rfl⟩
'''
open(out, 'w').write(src)
print('wrote', out)
