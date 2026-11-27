#!/usr/bin/env python3
"""Write a HasCircuitSize witness proof in the format of the merged L_meta_9921.lean.
Usage: genwit.py NAME n s 'FUNC' gates.json out.lean   (FUNC = the exact Lean function text from the statement)"""
import sys, json
NAME, n, s, FUNC, gf, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6]
C = json.load(open(gf))
G = 'PEqualNP.CircuitLowerBounds.GateOp.'
gates = ', '.join('{ op := ' + G + o + ', inputs := [' + ', '.join(map(str, ins)) + '] }' for o, ins in C)
k = len(C)
L = ['import Mathlib', 'import PEqualNP.Defs', '',
     f'theorem PEqualNP.Outside.{NAME} : PEqualNP.MetaComplexity.HasCircuitSize {n} ({FUNC}) {s} := by',
     f'  refine ⟨({{ gates := [{gates}], output := {n + k - 1} }} : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩',
     '  · intro g hg',
     '    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg',
     '    rcases hg with ' + ' | '.join(['rfl'] * k) + ' <;> simp',
     '  · intro x', '    revert x', '    decide +kernel']
open(out, 'w').write('\n'.join(L) + '\n'); print('wrote', out)
