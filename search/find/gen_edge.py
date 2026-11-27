import sys, itertools
# gen_edge.py NAME "edges" "gates" bound : gates like "OR(1,2) AND(0,8) ..."
NAME, E, G, bound = sys.argv[1], [tuple(map(int, e)) for e in sys.argv[2].split()], sys.argv[3].split(), int(sys.argv[4])
gates = [(g.split('(')[0].lower(), list(map(int, g[g.index('(')+1:-1].split(',')))) for g in G]
n = 8
for r in range(1 << n):
    W = [(r >> i) & 1 for i in range(n)]
    for o, (a, b) in gates: W.append(W[a] & W[b] if o == 'and' else W[a] | W[b])
    assert W[-1] == int(any(W[u] and W[v] for u, v in E)), r
print('circuit verified on all', 1 << n, 'inputs', file=sys.stderr)
fn = ' || '.join(f'(x {u} && x {v})' for u, v in E)
gl = ', '.join(f'⟨GateOp.{o}, [{a}, {b}]⟩' for o, (a, b) in gates)
ns = f'PEqualNP.Outside.{NAME}'
args = ' '.join(f'(x {i})' for i in range(n))
print(f'''import Mathlib
import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds

theorem ofFn8 (x : Fin 8 → Bool) : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  simp [List.ofFn_succ]

def c1 : Circuit := {{ gates := [{gl}], output := {n + len(gates) - 1} }}

theorem e1 : ∀ a b c d e f g h : Bool, c1.eval [a, b, c, d, e, f, g, h] = (fun x : Fin 8 → Bool => {fn}) ![a, b, c, d, e, f, g, h] := by
  decide

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(gates))} <;> simp

end {ns}

theorem {ns} : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ {bound} ∧ ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => {fn}) x := by
  refine ⟨{ns}.c1, {ns}.f1, by decide, fun x => ?_⟩
  rw [{ns}.ofFn8 x, {ns}.e1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)]
  congr 1
  funext i
  fin_cases i <;> rfl
''')
