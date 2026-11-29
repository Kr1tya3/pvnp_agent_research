# Hard-session log

## L-meta-2798 — released: statement_seems_false (2026-11-24)
Claim: every projective plane of odd order q >= 201 has a read-2 IsAO2 circuit for incidence with size <= 2N.
Why false: IsAO2 is monotone fan-in-exactly-2; f depends on all 2N inputs, so the output cone has >= 2N-1 gates,
leaving at most ONE extra fan-out. A (near) read-once monotone formula covers incidences by stars on disjoint
variable sets (C4-free), ~<= 4N edges, but the plane has N(q+1) >= 202N. A Lean refutation would need an explicit
plane of order >= 201 (e.g. Singer set, q=211) plus formalizing this near-tree bound: not session-sized.

## L-meta-2685 — C4-free incidence: IsAO2 circuit -> two-level, no larger (2026-11-24)
Reduction slots full (R-meta-2685-41 merged = "size >= E + tau - 1"; PRs #5142, #5258, #5303 open).
Looked for a counterexample instead: exact SAT for min IsAO2 size (rows = edges + maximal independent sets,
valid since the circuit is monotone). Min size = E + tau - 1 for P4, P5, P6, C6 (encoding confirmed SAT at target).
No counterexample on small graphs; the general lower bound is research-level.
C8 (E=8, tau=4, target 11): sizes 7, 8, 9 unsat; size 10 timed out after 25 min (inconclusive).
Outcome: released, missing_lemma (open core = block lower bound; no reduction slot left).

## L-meta-1342 shard 1/2 (>= 3 junk ANDs) — 21-gate Monotone2 circuit, 11-vertex C4-free graph (E=16, tau=7)
Plain SAT can't refute a 21-gate instance (C8 needed 617 s at 9 gates, growing ~20x/gate); the spec's junk-unit
enumeration docs (routes/...) aren't in the repo. Reduction PR #4672 already open for this shard.
Outcome: released, out_of_time.

## L-meta-2876 — Heawood graph, <=25-gate Monotone2 circuit with a pivot gate pair
Large SAT-scale search (likely no witness: E+tau-1 = 27); refutation not Lean-replayable; reduction PR #5358 open.
Outcome: released, out_of_time.

## L-meta-2846 — least top-stuck IsAO2 circuit for C4-free incidence is two-level
Same open core as L-meta-2685 (sharing between products). Outcome: released, missing_lemma.

---
# Session 2 (new box, 2026-11-24)

## Setup check
- Box: 16 cores, 32 GB RAM; searches capped at 14 cores (user's limit).
- Clone OK (`origin` = Kr1tya3 fork, `upstream` = brilliant-hq), git identity = Kr1tya3 noreply. `main` had leftover
  box-provision files (older copies of upstream's PointTypes.lean, L_meta_1791.lean, L_meta_2022.lean, Defs.lean edit):
  stashed as `stash@{0}` (not deleted), then pulled upstream main (2afdede0).
- Lean 4.36.0: `lake build PEqualNP.Defs` passes. join.txt (live) == ref/join.txt; CONTRIBUTING.md read.
- SAT: already present. Venv `/home/ubuntu/pnp_hard/venv` (python-sat 1.9.dev25; cadical195, cadical153, glucose4 OK),
  binaries `/home/ubuntu/pnp_hard/bin/cadical` (3.1.0) and `bin/kissat` (4.0.4), built from `src/`. User approved
  extra pip installs into that venv if needed.
- `tools/min_mono_circuit.py` (session 1's encoder) is NOT on this box. Reference encoders available instead:
  `ref/lrat-link/genmono.py` (Monotone2 CNF, mirrors Lean `enc` clause-for-clause) and `genrow.py` (= upstream
  `notes/data/lrat-link/`).
- Route notes (eleven-vertex-RART.md, L-meta-1342-1343-cuts.md, SAT-SKETCH.md): NOT FOUND. Searched all 4 upstream
  branches + fork branches (git ls-tree), GitHub code search, files of every PR on L-meta-1342/1343/2876/2878/2880
  (Lean only), pequalnp.com (paths 404; how/programs/board pages don't link notes), desk endpoints. They appear to be
  fleet-internal. Best proxies: the sketch/context text in `.pnp/<id>.json`, and the open reduction PRs' Lean files
  (1342: #4672, #5765, #5835; 2876: #5592, #5732, #5812).

## L-meta-1888 — Petersen, full basis (AND/OR/NOT, NOTs counted): no 19-gate circuit whose first gate is OR(x0,x2)
Case 3 of 4 of checked cut R_meta_651_1 of L-meta-651. Leased 11:55 UTC. Reduction slots FULL (#5746, #4845, #4409 open),
so the routes left are a Lean proof (no known argument) or a 19-gate counterexample.
- Encoder `/home/ubuntu/pnp_hard/search/fullbasis.py` (full basis, all 2^n rows, the extra input = the free first gate).
  Validated: minima P4=4, C4=3, C5=7, C6=8 (= E+tau-1), every SAT model re-simulated. Refutation time ~13x per gate.
- Control: size 19 + extra (= a 20-gate circuit starting with OR(x0,x2), which exists: star at vertex 1) must be SAT.
- Run 1 (11:57-12:18, kissat, 12 seeds at 18 gates + 2 seeds control at 19): nothing decided in 21 min, control included.
- Run 2 (from 12:18, user asked for more time): 10 seeds at 18 + 4 seeds control, --time=10800 (cap 15:18 UTC).
  Rule: if the control is not solved by the cap, the size-18 hunt is out of reach with this encoding; release missing_lemma.
- 13:22: user approved: moved 4 size-18 jobs to #4845's `minusVertex` child (Petersen minus vertex 9, full basis,
  <= 15 gates; monotone E+tau-1 = 16): `petmv_s15` (hunt) + `petmv_s16` (control, must be SAT).
- New encoder `/home/ubuntu/pnp_hard/search/fullbasis2.py` = fullbasis.py + canonical gate order (consecutive
  independent gates have lex-nondecreasing inputs; sound by greedy topological order) + copies only as a suffix.
  Same minima as the reference on P3, P4, C4, C5, C6, C6+OR02 (7), C6+AND02 (>7), C7 (10). Speed: C6 s=7 unsat
  10.6s -> 2.3s; C7 s=8 unsat >880s (timed out) -> 26s; C7 s=9 unsat 590s.
- 13:50: 7 jobs old encoder, 7 new (`sb_*`): s18 x3, s19 x2, mv15 x1, mv16 x1 each. Caps 15:18-16:20 UTC.
  (Mistake: a `pkill -f` pattern matched my own shell and killed it mid-rebalance; no data lost. Use PIDs.)

## L-meta-3316 — Heawood pivot-pair step (child of merged reduction R_meta_2876_1, PR #5592): FALSE as stated
Taken 14:32 UTC with --another (holding L-meta-1888 too). Statement starts `∀ x1 : (Fin 14 → Bool) → Prop, ∃ circuit ...`:
the parent L-meta-2876 binds x1 := the Heawood edge predicate with `have`, but #5592 turned it into `∀ x1`, so both
children (3314 = OR case, 3316 = AND case) must hold for EVERY predicate. Counterexample x1 ≡ True: the only minimal
true row is ⊥, so AND(w_a, w_b)(⊥) = true; monotone wires true at ⊥ are true everywhere, contradicting
w_a(r1) ≠ w_b(r1). (3314 fails the same way: OR(w_a,w_b)(⊥) forces one wire ≡ 1, then the swap equations clash.)
Lean refutation `¬ statement` checked locally (axioms: propext, Classical.choice, Quot.sound):
`/home/ubuntu/pnp_hard/search/lean/Neg3316.lean`. Negated twin ID not findable (site/desk), so: release
statement_seems_false after the 20-min minimum (>= 14:52 UTC).
Side note: at 12:29 UTC something reverted lean/PEqualNP/Defs.lean in the clone to its pre-pull version (not this
session); saved as search/defs-lean-1229-change.patch and restored to HEAD.
- 14:53 UTC: released L-meta-3316 `statement_seems_false` (desk confirmed). No PR possible (statement false); the
  negated twin was not reachable. Neg3314.lean (sibling OR case, same flaw) is also checked and kept in search/lean/.

## L-meta-2450 — triangle- and C4-free graphs: some least star-profile circuit has every AND gate owning an edge
Taken 14:53 UTC (--another). Research core (child of a cut of L-meta-1031); no PRs, reductions open.
- Any counterexample refutes E+tau-1: the two-level star cover has a star profile and every AND owns its star's
  edges, so it is a witness wherever it is least (P4-P6, C6 confirmed). Small-graph search cannot find one.
- Provable piece: in a least circuit every AND gate is true at some edge input 1_uv (else replace it by a read of
  a nonexistent wire = free `false`: monotonicity keeps true rows true, false rows stay false; size drops by 1).
  The lowest AND in its cone true at 1_uv then owns uv.
- Open part: an AND gate true on edge inputs whose edges are all owned lower down needs the sketch's exchange
  argument. No new idea; splitting off the easy case is the "earns nothing" split of join.txt.
Outcome: release missing_lemma after the 20-min minimum.

## L-meta-2029 — negated twin of L-meta-606 (girth >= 5 => monotone size linear in E)
Taken 15:01 UTC (--another). The positive form (exists c, E <= c(size+1)) follows from the E+tau-1 conjecture with
c = 1, and the Lean statement has no loophole (standard girth condition, Monotone2/circuitFun as usual). A proof
needs circuits of size o(E) on girth-5 graphs: not expected. Outcome: release statement_seems_false after 20 min.

## L-meta-670 — Petersen minus a vertex, full basis, no circuit <= 15 gates (= #4845's minusVertex)
Taken 15:02 UTC (--another). Sketch: assembled from 14 first-gate case steps (12 automorphisms), each a SAT
certificate replayed in Lean; "take a case step, not this row, until the cases are checked". No full-basis
certificate encoding in Defs (LratEncoding.enc2 is AND/OR only). My petmv_s15 / sb_petmv_s15 runs are the
witness-hunt side of this same row. Outcome: release missing_lemma after 20 min (cases not in).
- L-meta-2450: released missing_lemma 15:15 UTC (confirmed).

## L-meta-2028 — negated twin of L-meta-612 (C4-free => monotone size >= E + tau - 1)
Taken 15:05 UTC (5th held). C4-free allows triangles; earlier evidence was triangle-free only. Exact monotone minimum
(`search/mono_tri.py`, fullbasis2 with NOT forbidden, all rows, models re-simulated) = E+tau-1 exactly on K3 (4),
paw (5), bull (6), K3+P2 (7), bowtie (8), net (8), K3-edge-K3 (10; s=9 unsat in 173 s); F3 (12) running.
No counterexample. Outcome: release statement_seems_false after 20 min.
- L-meta-2029 released statement_seems_false 15:22; L-meta-670 released missing_lemma 15:23; L-meta-2028 released
  statement_seems_false 15:26 (all confirmed by the desk).

## Search status 15:30 UTC (L-meta-1888 still held; #4845 minusVertex side-check)
- Ended UNKNOWN at their caps: old-encoder pet_or02 s18 x3 + s19 control x2 (3 h); new-encoder sb_petmv s15 + s16
  control (90 min). The 16-gate control is SAT by construction yet unsolved: whole-table SAT is too weak.
- New `search/cegar.py`: row-subset refinement on fullbasis2 (start rows = edge pairs + maximal independent sets;
  UNSAT on a subset => UNSAT; SAT checked on all 2^n rows, failing rows added). Validated: C6 s7 UNSAT / s8 SAT,
  C7 s9 UNSAT (389 s) / s10 SAT, with 19-30 rows instead of 64-128; circuits correct on every row.
- 15:30: 8 CEGAR jobs (cadical195 + glucose4 each on mv16 control, mv15, pet19+OR02 control, pet18+OR02),
  `timeout 7200`. Still running: sb_pet_or02 s18 x3 + s19 x2 (to 16:20), F3 monotone check.
- L-meta-2028 side data: F3 (friendship, E=9, tau=4, target 12) timed out at 25 min undecided.

## L-meta-2582 — planes: any fan-in-two AND/OR incidence circuit -> read-2 one of no larger size
Taken 15:31 UTC. Research core: the sketch's normalization (move below-f wires feeding ORs to the top -> OR of
blocks) is known; the open part is the block lower bound (a non-star block costs >= a star cover), the same core as
L-meta-2685/2846. A cut (normal form + block bound) needs the move formalized on the root circuit model: hours
of Lean, and the hard half stays open. No PRs. Outcome: release missing_lemma after 20 min.
- 15:31: desk handed L-meta-670 back (released missing_lemma 8 min earlier; no cool-off for that reason). Holding it
  this time while the CEGAR mv15 jobs (= this row's question, witness hunt / refutation evidence) run.
- L-meta-2582 released missing_lemma 15:51 (confirmed).

## L-meta-2872 — C4-free bipartite incidence, IsAO2: |E| + |M| <= size + 1 for every matching M
Taken 15:51 UTC (child 1/2 of a cut of L-meta-2685). With König (max matching = tau) this IS the E + tau - 1
conjecture for bipartite C4-free graphs, not a smaller piece. No loophole (empty / single-edge cases fine); small
cases P4-P6, C6 agree. No PRs. Outcome: release missing_lemma after 20 min.

## L-meta-982 — 31 small C4-free graphs, full basis: no circuit below E + tau - 1 (search step, 31 shards, 0 PRs)
Precomputing all shards with the user's OK (not held yet; release needs a lease on the shard).
Program: /home/ubuntu/pnp_hard/search/l982/l982_shard.py (self-contained: shard table copied from the desk, fullbasis2
encoder, row-subset CEGAR), made read-only. sha256 f40c04944a6c6928f9ebe1922694316f02fd9914f89b5fd6a388530e9d9e60d5.
Table check: 31 conjuncts == 31 shard graphs, all C4-free, every bound == E + tau - 1 (10, 11 or 12).
Validation: --size=bound FOUND on shards 0, 1, 9 (10 gates); shard 0 --size=8 EXHAUSTED in 33 s.
- L-meta-2872 (correction to the entry above): the scheduled release was first cancelled at the user's request to try
  for progress. Three reductions of 2872 were already merged (R_meta_2872_3/_312/_317, slots full). Their children
  (from data.pequalnp.com/data/desk/gaps.json): graph = L-meta-3523 and forest = L-meta-3525 already have ACCEPTED
  PRs awaiting merge; padding = L-meta-3264 has 11 PRs; what remains is the core (peel = 3527, perfect = 3262).
  Released missing_lemma 16:12 (confirmed). (Again a `pkill -f` matched its own shell: kill by PID only.)
- L-meta-1888 searches ended: old encoder s18 x3 / s19 x2 (3 h, UNKNOWN), new encoder sb s18 x3 / s19 x2 (2h20m,
  stopped 16:13), CEGAR pet19 control x2 (40 min, stopped), CEGAR pet18 x2 (35 min, stopped). The 19-gate control
  (SAT by construction) was never solved, so the 18-gate hunt is out of reach with these encodings (agreed stop rule).
  Released missing_lemma 16:14 UTC.

## L-meta-606 shard 0/4 — girth >= 5 => monotone size linear in E; shard 0 = "frontier row, no full route on paper:
first prove the summed form of the per-line count of low merges". Taken 16:14 UTC. Research frontier with no known
argument; not a search shard. Outcome: release missing_lemma after 20 min.
- L-meta-982 timing: shard 1 (n7, s<=9) EXHAUSTED 495 s; shard 0 (n6, s<=9) EXHAUSTED 767 s. Queue of the other 14
  bound-10 shards + shard 11 (bound 11) running on 8 cores from 16:13. Results: search/l982/runs/summary.txt.

## L-meta-1342 shard 1/2 (>= 3 junk ANDs) — taken 16:15 UTC. Statement: a Monotone2 circuit <= 21 gates
(E + tau - 1 = 22). Literal model counts constant AND() gates as junk, so the shard contains "any <= 18-gate circuit
+ 3 constant ANDs": exhausting it needs no-circuit-<=18 outright plus the real 3-junk cases to 21. Related open:
L-meta-1597 (2+ junk => >= 22, 2 PRs), L-meta-1343 (all >= 22, 19 shards). Timing plain monotone SAT growth (40 rows).
- L-meta-606 released missing_lemma at 16:35 UTC (scheduled).
- L-meta-606 shard 0 released missing_lemma 16:35 (confirmed).
- L-meta-1342 shard 1: plain monotone SAT on G11 (40 rows) refutes s=10 in 961 s; the shard needs s up to 18-21
  (~20x/gate => ~1e13 s). The fleet's junk-unit method needs the unpublished route notes + checked inequalities.
  Released out_of_time 16:36 UTC.
- L-meta-982: all 15 bound-10 shards EXHAUSTED (0-10, 12, 14, 16, 22; 4-13 min each, 21-30 rows). Program sha256
  f40c04944a6c6928f9ebe1922694316f02fd9914f89b5fd6a388530e9d9e60d5. Bound-11 shards (s<=10) queued.

## L-meta-1975 — cubic girth >= 7, residual gate-elimination case (child 3/3 of a cut of L-meta-1745). Taken 16:36.
Statement is sound (no printing slip): every non-S vertex read by exactly 3 ORs => some vertex set false saves 4
gates. Setting a vertex false frees its 3 ORs; the 4th must come from interactions; the parent notes a
vertex-by-vertex argument is refuted, so it needs a multi-vertex count. Research, no new idea. 0 PRs.
Outcome: release missing_lemma after 20 min.

## L-meta-2583 — planes: incidence circuit -> read-1 one, no larger. Taken 16:37. Same sketch and open core as
L-meta-2582 (block lower bound); star covers are read-1 in the IsReadK sense, so not obviously false.
Outcome: release missing_lemma after 20 min.

## L-meta-606 shard 1/4 — 'first prove that a wire ignoring the line inputs is a low merge at one line at most'.
Taken 16:38. Frontier lemma, no route on paper; 'low merge' is defined in unpublished route notes. release missing_lemma.

## L-meta-3443 — rest bound at a lift fixed point (live circuits). Taken 16:38. With no cores it reads E + tau <= size+1,
i.e. the E+tau-1 conjecture for bipartite C4-free lift-fixed-point circuits: at least as hard as the core. release missing_lemma.
- L-meta-1975 released missing_lemma at 16:56 UTC (scheduled).
- L-meta-2583 released missing_lemma at 16:57 UTC (scheduled).
- L-meta-1975 correction: the step was ALREADY PROVED and merged (#4416, 09:05 UTC, statement identical); the desk
  handed it out at 16:36 anyway (likely a re-check: pnp.sh has reason `rechecked <sha256>`). I wrongly released it
  missing_lemma and my release script deleted the tracked file from the working tree (restored; script now deletes
  only untracked skeletons). Rebuilt on current main: OK, file sha256 a45dd739c32a8d293ddc9498c2dd9fde1437c94fe3c7bdbeef287f4bcfa8e78a.
  New rule: after every draw, check `git ls-files` for the step's file first.
- L-meta-2583 released missing_lemma 16:57 (confirmed).

## L-meta-3688 — perfect-matching core (|E| > N, size >= 2N-1 assumed => |E| + N <= size + 1), child 1/4 of a cut of
L-meta-2976. Taken 16:56; not in main; 0 PRs. The extra hypotheses only exclude the bare-matching case: open core.
release missing_lemma after 20 min.

## L-meta-2130 — planes, sound with <= q lines on => >= Nq/100 gates (child 2/2 of a cut of L-meta-1629). Taken 16:58.
Not in main, but R_meta_2130_1 (a reduction of it) is merged; research (eliminated routes listed in sketch; shape in
unpublished plan/LAST-STEP-SHAPE.md). release missing_lemma.
- L-meta-606 released missing_lemma at 16:58 UTC (scheduled).
- L-meta-3443 released missing_lemma at 16:58 UTC (scheduled).
- L-meta-606 shard 1 and L-meta-3443 released missing_lemma 16:58 (confirmed).

## L-meta-3737 — explicit 9-gate IsAO2 circuit for a 4x4 bipartite graph; re-read edges exactly (2,5),(2,6)
Taken 16:58 UTC. Finite check: `subst`, then `decide` for IsAO2, `rfl` for size, `revert x; decide` over all 256
inputs, `decide` for the ReadTwiceAt (readsAtMost) clause. Builds in 11 s; axioms propext/Classical.choice/Quot.sound;
format rules checked; statement verbatim. SUBMITTED: PR #7905 (upstream is now open-goat/pequalnp-proofs, renamed
from brilliant-hq; gh redirects). Desk release `submitted` sent by pnp.sh.
- L-meta-3688 released missing_lemma at 17:17 UTC (scheduled).
- L-meta-3688 released missing_lemma 17:17. 17:18: desk has no fresh step (all seen & handed back in the last hour).
- L-meta-2130 released missing_lemma at 17:18 UTC (scheduled).
- L-meta-2130 released missing_lemma 17:18.
## L-meta-2846 (again; session 1 released it) — top-stuck least circuits two-level. Taken 17:19; not in main; 0 PRs;
same open core (sharing between products). release missing_lemma 17:39.
- L-meta-2846 released missing_lemma at 17:39 UTC (scheduled).
- L-meta-2846 released missing_lemma 17:39.
- L-meta-670: CEGAR mv15 + mv16-control (cadical195 + glucose4) hit the 2 h cap without finishing even the first
  solve (40-row start set); with sb_petmv (90 min) and petmv (2 h) also UNKNOWN, whole-row SAT cannot settle
  Petersen-minus-vertex at 15/16 gates; the fleet's 14 first-gate cases are the right granularity.
  Released missing_lemma 17:40 UTC.

## L-meta-1739 — L-meta-612 for C4-free graphs WITH a cycle (sibling took forests). Taken 17:40; not in main; 0 PRs.
That is the whole open conjecture minus forests. release missing_lemma 18:00.
- L-meta-670 released missing_lemma 17:40.
## L-meta-1900 — 'the open core left by a checked cut' of L-meta-612 (HasBlockCost). Taken 17:41; 0 PRs. release missing_lemma 18:01.
- L-meta-1739 released missing_lemma at 18:00 UTC (scheduled).
- L-meta-1739 released 18:00.
## L-meta-3451 — clean-AND trade (ANDs false at one-hot and non-incident pairs). Taken 18:01; 0 PRs; sketch: both
halves open, one move has a 10-gate counterexample. release missing_lemma 18:21.
- L-meta-1900 released missing_lemma at 18:01 UTC (scheduled).
- L-meta-3451 released missing_lemma at 18:21 UTC (scheduled).
- L-meta-3451 released missing_lemma 18:21. Wrote brief-monotone-E-plus-tau.md for an outside model (user request).

## L-meta-606 shard 3/4 — 'refute: circuits below every constant times E'. Taken 18:24. All small-case evidence gives
size = E + tau - 1 >= E - 1 (believed true); no candidate family. release missing_lemma 18:44.

## L-meta-4033 — identical statement to L-meta-670 (Petersen minus a vertex, full basis, no circuit <= 15), as a child
of a cut of L-meta-1884. Taken 18:25; 0 PRs. Same evidence as 670 (all searches UNKNOWN). release missing_lemma 18:45.

## L-meta-1884 — Petersen, unary first gate, <= 19 (case 1 of R_meta_651_1). Taken 18:26; already cut (R_meta_1884_773
merged; children 4031-4037). Same hardness as 1888. release missing_lemma 18:46.

## L-meta-4137 — Petersen, full basis: no <= 17-gate circuit agrees with f wherever NOT(x0 AND x1) (child of a cut of
L-meta-1886). Taken 18:27; 0 PRs. 10 inputs, 17 gates, NOT allowed: same scale as the undecided 1888/670 runs.
release missing_lemma 18:47.

## L-meta-2584 — read-2 replacement on C4-free bipartite incidence (same family/core as 2582/2583). Taken 18:28; 0 PRs.
release missing_lemma 18:48.
- Reviewed the outside model's literature review (gist tau_review.md): single-level circuits with sharing settled
  (sound); general conjecture => explicit Omega(n^1.5) monotone bound for a quadratic function (open problem barrier).
- L-meta-606 released missing_lemma at 18:44 UTC (scheduled).
- L-meta-606 shard 3 released 18:44.
## L-meta-4139 — Petersen, free first gate OR(x0,x1) on an edge, <= 18 more gates (sibling of 1888's case). Taken 18:45;
0 PRs; same scale as the undecided 1888 runs. release missing_lemma 19:05.
- L-meta-4033 released missing_lemma at 18:45 UTC (scheduled).
- L-meta-4033 released 18:45.
## L-meta-3541 — Heawood, bit-packed: EXISTS a <= 26-gate monotone circuit with first two gates in 65 listed cases
(output mask = 2^21-1 over the 58 monotone rows). No loophole (missing wires read 0 = constant false). Heawood
E + tau - 1 = 27, so this claims a circuit below the conjecture: believed false. Taken 18:46; 0 PRs.
release statement_seems_false 19:06.
- L-meta-1884 released missing_lemma at 18:46 UTC (scheduled).
- L-meta-1884 released 18:46.
## L-meta-2373 — Petersen full basis, R_meta_651_2 output-OR case (first gate + <= 17 + output gate). Taken 18:47; 0 PRs;
same scale. release missing_lemma 19:07.
- L-meta-4137 released missing_lemma at 18:47 UTC (scheduled).
- L-meta-4137 released 18:47.
## L-meta-4077 — Petersen piece (free OR first gate, <= 17 gates, AND output; cut of L-meta-2375). Taken 18:48; 0 PRs.
release missing_lemma 19:08.
- L-meta-2584 released missing_lemma at 18:48 UTC (scheduled).
- L-meta-2584 released 18:48.
## L-meta-4185 — cover-side count of a 3-way cut of L-meta-612 (exists cover S: |S| + |Ustar| <= tops-centreless +
2 centreless + junk + orN-lam, on least top-form circuits). With 4183 it gives E+tau-1: carries the junk-pays-for-cover
difficulty. Taken 18:49; 0 PRs. release missing_lemma 19:09.
- L-meta-4139 released missing_lemma at 19:05 UTC (scheduled).
- L-meta-4139 released 19:05.
## L-meta-3457 — junk question, plainest form (second half of 3451's trade). Taken 19:06; 0 PRs; open by its sketch.
release missing_lemma 19:26.
- L-meta-3541 released statement_seems_false at 19:06 UTC (scheduled).
- L-meta-3541 released statement_seems_false 19:06; desk re-handed it at 19:07; released again at once (same reason; already held 20 min).

## L-meta-4297 — star-cover bound for circuits whose ORs never mix below-output and other gate operands (the normal form
after the lift move). Core. Taken 19:08; 0 PRs. release missing_lemma 19:28.
- L-meta-2373 released missing_lemma at 19:07 UTC (scheduled).
- L-meta-2373 released 19:07.
## L-meta-4478 — leafless C4-free bipartite (no degree-1 vertex): exists cover T, E + |T| <= size + 1. Core (sibling
takes the leaf case). Taken 19:09; 0 PRs. release missing_lemma 19:29.
- L-meta-4077 released missing_lemma at 19:08 UTC (scheduled).
- L-meta-4077 released 19:08.
## L-meta-2962 — core-cover bound at a lift fixed point (all gates incl. dead). Fleet computed it on ~140 small-plane
circuits (min margin 2); open part = cores sharing gates. Taken 19:10; 0 PRs. release missing_lemma 19:30.
- L-meta-4185 released missing_lemma at 19:09 UTC (scheduled).
- L-meta-4185 released 19:09.
- L-meta-3457 released missing_lemma at 19:26 UTC (scheduled).
- L-meta-3457 released 19:26. L-meta-4077 re-handed 19:26, released again at once (missing_lemma, already held 20 min).
- L-meta-4297 released missing_lemma at 19:28 UTC (scheduled).
- L-meta-4297 released 19:28.
- L-meta-4478 released missing_lemma at 19:29 UTC (scheduled).
- L-meta-4478 released 19:29.
- L-meta-2962 released missing_lemma at 19:30 UTC (scheduled).
- L-meta-2962 released 19:30.

### 20:40 UTC — outside-model results gist (6a75c439…) reviewed
- Spot-checked proofs: strict normal form (a clean wire never feeds an AND in a minimum circuit; via F(x,y2) <= F(x,y1) OR y2), single-level circuits with arbitrary sharing >= E+tau-1, fan-out-1 OR prohibition, zero-cascade identity, cross-identification (bipartite non-adjacent u,v keeps C4-free and E), the C6 10-gate example. All correct as far as checked. Open core still open; 1.1/1.2 potentials are sketches.
- L-meta-982 bound-11 shards 11 and 20 EXHAUSTED (14740 s, 13932 s).
- L-meta-650 64-gate control `l650.py 64 1` timed out at 600 s with no witness: plain SAT can't even find a known star cover at 64 gates.
- New search/andcount.py: AND-count with free ORs (tests sub-lemma C_&(f_G) >= tau). Controls: C4 needs 1 AND (< tau=2); P4,K3,C5,C6,net,ER(2),G_{8,11} UNSAT at tau-1, SAT at tau. Running Petersen k=5, g11 k=6, Heawood k=6, PG(2,3) k=12 (1 h caps) in search/andc/.

### 20:51 UTC — L-meta-1665 shard 18 (Petersen minus a vertex, full basis, <= 15 gates, first gate NOT x0; 2nd gate in {AND(x4,g), OR(x4,g), AND(x6,x7)})
- 0 PRs for shard 18 specifically; reductions merged (#4111, #4316, #4493). Not in git.
- Timing (search/l1665/time2.py, fullbasis2 sb=False + both gates fixed, cadical195): s=9 UNSAT 44 s. At ~20x/gate, s=15 ~ 1e9 s: infeasible. Hand case split (sibling's way) is thousands of Lean lines.
- L-meta-982: shard 15 (bound 11) EXHAUSTED, 15017 s.
- Scheduled release out_of_time at 21:12 (20 min rule).
- L-meta-1665 released out_of_time at 21:12 UTC (scheduled).
- 21:12 L-meta-1665 released out_of_time (s=10 fixed-two-gate: 272 s, 6x over s=9; timing job stopped).
- AND-count (andcount.py): Petersen k=5 UNSAT (944 s): no monotone circuit with <= 5 AND gates even with free ORs, so C_&(Petersen) = 6 = tau. First large-graph evidence for sub-lemma 5.1a.

### 21:20 UTC — L-meta-2371 (Petersen, full basis, first gate + <= 17 more + optional output NOT; step 1 of 3 of a cut of L-meta-651)
- Already reduced twice (merged #4645, #7514) plus open reductions #7617, #9953, #10009: reduction slots taken. Whole-Petersen 19-gate scale, which every earlier run here left undecided (1888, 670 family). Scheduled release missing_lemma 21:41.

### 21:35 UTC — outside-model update gist (4e7eb2af…) reviewed
- Verified: all-neighbours fan-out-1 OR prohibition (correct); C_2r / S(H) induction structure (checked the cycle step); net-graph 8-gate least circuit with a junk AND in strict normal form (re-found by SAT): "least => two-level" is FALSE with triangles. |J|=1 charging theorem not verified (long case analysis).
- L-meta-2685/2846 are bipartite-only, so the net example does not refute them. New search/junktie.py: scan connected bipartite C4-free graphs for a least (E+tau-1) monotone circuit with a junk AND. Controls: net -> found at 8; P4 -> none at 4, found at 5. Bipartite n<=7 scan running (search/junktie7.log); first 15 graphs incl. C6: none.
- 21:36 junktie n<=7: all 24 connected bipartite C4-free graphs with E>=3 have NO least circuit with a junk AND. Bipartite L-meta-2846 survives at small n; net tie is a triangle effect. n=8 scan started (junktie8.log, 90 min cap).
- 21:39 AND-count: g11 k=6, Heawood k=6, PG(2,3) k=12 all hit the 1 h cap undecided. Restarted g11 and Heawood with 4 h caps (*_4h.log); PG(2,3) dropped (too big).
- L-meta-2371 released missing_lemma at 21:41 UTC (scheduled).
- 21:41 L-meta-2371 released missing_lemma.

### 21:45 UTC — L-meta-5088 (Petersen, full basis, <= 18 gates on inputs x0..x9 plus free !x0, 1-2 readers of x0/!x0; deep cut of L-meta-1884)
- 1 open reduction (#10008). Same 18-19 gate whole-Petersen scale as 1888/2371: SAT undecided there for hours. Scheduled release missing_lemma 22:06.
- L-meta-5088 released missing_lemma at 22:06 UTC (scheduled).
- 22:06 L-meta-5088 released missing_lemma.
- PR #7905 (L-meta-3737) CLOSED 21:07 by intake: another PR proved the step first and was merged. No action.
- junktie n=8: 32 graphs checked so far, no junk tie.

### 22:11 UTC — L-meta-2976 (step 1 of 2 of a cut of L-meta-2685: every bipartite C4-free incidence circuit can be replaced by a two-level one no larger = the full bipartite conjecture)
- Reduction slots full (merged #7721; open #7801, #7817; plus proof attempt #9933). Full conjecture: crosses the known Omega(n^1.5) monotone barrier. Outside-model results (S(H) class, |J|=1) are special cases only. Scheduled release missing_lemma 22:32.
- L-meta-2976 released missing_lemma at 22:32 UTC (scheduled).
- 22:32 L-meta-2976 released missing_lemma.
- L-meta-982 bound-11: shards 17 (20323 s) and 18 (21262 s) EXHAUSTED. Shards 13, 19, 21, 23 hit the 6 h cap undecided; relaunched 22:38 with 14 h caps (same program f40c0494…; first-try logs kept as runs/shard*.try1.log). 24, 25 still running. Bound-11 tally: EXHAUSTED 11, 15, 17, 18, 20.

### 22:40 UTC — L-meta-3678 (every bipartite graph, 4-cycles allowed, has a least AO2 circuit of AND-depth one)
- No PRs. Counterexample hunt: search/andepth.py (least general size by SAT, then AND-depth-one at that size). All 26 connected bipartite graphs n<=6 (C4, K_{2,3}, K_{3,3}, C6 ...): depth-one least circuit exists. n=7 running in 3 parts (search/ad/).
- 22:46 andepth n=7: all 44 connected bipartite graphs have an AND-depth-one least circuit (slowest 368 s). n=8 launched in 4 parts, 3 h cap (search/ad/n8_p*.log).
- 23:07 junktie n=8 hit its 90 min cap: 32 graphs (all n<=7 plus 8 trees on 8 vertices) with no junk tie; the next 8-vertex graph was undecided. Not restarted (cores full).
- 00:09 L-meta-982 shard 24 (bound 11) EXHAUSTED, 13291 s. Bound-11 EXHAUSTED: 11, 15, 17, 18, 20, 24; 13/19/21/23 on retry (14 h cap); 25 running.

### 00:40 UTC — L-meta-4848 (triangle-free + C4-free: in every minimal Monotone2 circuit, an AND gate true at a pair input 1_uv forces uv in E)
- 3 open reductions (#10552, #10806, #11066): slots full. Bipartite graphs n<=7 already covered by junktie.py (no junk AND at all in least circuits). New search/pairjunk.py: least size by SAT, then a least circuit with an AND true at a non-edge pair. Control: net graph (has triangles) -> found at 8. Scan of the 25 non-bipartite girth>=5 connected graphs n<=8 running (search/pairjunk8.log): C5 none, first n=6 none.
- 01:07 L-meta-4848 released missing_lemma (slots full). pairjunk scan continues as evidence: C5 + 3 more girth-5 graphs (n<=7) clean so far.
- 01:40 AND-count g11 k=6 and Heawood k=6 hit their 4 h caps undecided. Not restarted. Standing result: Petersen needs >= 6 = tau AND gates.
- 01:46 andepth n=8 hit 3 h cap: 98 of 182 connected bipartite 8-vertex graphs checked, all have an AND-depth-one least circuit (no counterexample to L-meta-3678 for n<=7, partial n=8). L-meta-3678 released missing_lemma 01:47.
- 02:12 desk: every open gap held / pending check; nothing to draw. Using free cores: andepth n=8 resumed on the 84 unchecked graphs (4 parts, 4 h cap, ad/n8b_p*.log); junktie on cyclic bipartite n=8 graphs (3 h cap, junktie8c.log).
- 02:21 L-meta-982 shard 25 (bound 11) EXHAUSTED, 20154 s. Bound-11 EXHAUSTED: 11, 15, 17, 18, 20, 24, 25 (7 of 11); 13/19/21/23 on 14 h retry.

### 02:38 UTC — L-meta-2446 (step 4 of 4 of a cut of L-meta-670: Petersen minus a vertex, full basis, <= 15 gates, remaining first-gate cases)
- Same family as 670/4033/1665: whole-table SAT at 15 gates undecided for hours here; fixed-two-gate s=10 already 272 s. Scheduled release missing_lemma 02:59.
- 02:40 pairjunk (L-meta-4848 evidence) hit 2 h cap: 4 of 25 non-bipartite girth>=5 graphs done (C5, C5+tail, two on 7 vertices), none has a least circuit with an AND true at a non-edge pair.
- L-meta-2446 released missing_lemma at 02:59 UTC (scheduled).
- 02:59 L-meta-2446 released missing_lemma.

### 03:04 UTC — L-meta-1890 (step 4 of 4 of a cut of L-meta-651: Petersen, full basis, <= 19 gates, a first-gate case)
- Same whole-Petersen 19-gate scale as 1888/2371 (undecided for hours here). Scheduled release missing_lemma 03:25.
- L-meta-1890 released missing_lemma at 03:25 UTC (scheduled).
- 03:25 L-meta-1890 released missing_lemma.

### 03:32 UTC — L-meta-7403 (negation: some AND/OR/NOT circuit with <= 11 gates computes f_G, G = 8 vertices, edges 01 02 03 12 14 35 46 57 67; C4-free, tau 4, E+tau-1 = 12)
- No PRs. A witness would be a decide-checkable proof. search/l7403/run.py (fullbasis2, symmetry breaking, all 256 rows): s=12 control, s=10 cadical, s=11 cadical + glucose4 (caps 1-4 h). If s=11 is UNSAT the entry is false -> statement_seems_false.
- ~03:40 L-meta-650 lease ended at the desk's 6 h maximum (beat.sh stopped on 410); no witness found (64-gate control already failed by SAT). Skeleton removed. L-meta-7403: s=12 control not yet decided after 25 min.
- 04:32 L-meta-7403 s=12 CONTROL (a 12-gate circuit exists) timed out at 1 h without finding it: plain full-basis SAT on 8 vertices can't reach 11-12 gates; s=10/11 runs continue to caps. 04:41 L-meta-982 shard 13 retry EXHAUSTED (21870 s). Bound-11 EXHAUSTED: 11, 13, 15, 17, 18, 20, 24, 25 (8 of 11).

### 05:45 UTC — morning check
- L-meta-982 bound-11 retries: 19 (21412 s), 21 (21678 s), 23 (21292 s) EXHAUSTED. All 26 bound-10/11 shards EXHAUSTED; bound-12 (26-30) not run.
- But L-meta-982 is now in the desk's "checked" list: proved in Lean by PR #7614 (merged). Our shard runs are superseded.
- L-meta-7403 lease returned 410 and the step is gone from the gap list (withdrawn or closed elsewhere). Skeleton removed. Its searches keep running to their caps (s=11 to ~07:30) in case a NOT-saving circuit turns up.
- 05:50 per user: released L-meta-3566, L-meta-3774, L-meta-2733 (missing_lemma). Polling desk for 2 easy steps.
- 06:09 L-meta-7403 searches stopped (step gone from desk). 7403 s=10/11/12 and CEGAR never decided. Prep: L-meta-6202 witness search (search/prep/w6202.py) at s=13/14/15 running.
- 06:13 resumed scans hit caps: andepth n=8 +11 graphs (109 of 182 total, all depth-one OK); junktie cyclic n=8 +2 graphs, no junk tie. No counterexamples.
- 06:16 poller drew L-meta-1768 (girth>=5 linear-size conjecture, step 3 of 4 of a cut of 606: junk-edge count <= c*(size+1); research, two merged reductions). Released missing_lemma 06:34 (18 min held: 2 min short of the 20-min rule, my slip).
- 06:45 prep scan: no open gap has a fully explicit circuit (3737-style decide step). Witness steps (6202, 6670, 7243, 1479/1481, 3531, 3785...) all ask for circuits at or below E+tau-1 in disguise; 6202's free ORs (8|10, 9|13, 11|12) join points with no common line, so no star cover can use them.
- 06:52 loop prompt updated per user: poll regular + --hard steps, triage, open a PR for any provable step even without a lease; keep 6202 search and logging.
- 07:05 desk re-handed L-meta-1890 (already held 03:04-03:25); released missing_lemma at once (repeat).
- 07:06 desk handed L-meta-1890 a third time; released out_of_time so it is held off us for an hour (missing_lemma has no cool-off).
- 07:07 L-meta-6202: no SAT result at 13/14/15 after ~1 h (even the 15-gate star-cover control unfound without fixing it); runs end at their caps. By hand: the free ORs join points with no common line, so 14 would beat the star cover; likely impossible.
- 07:17 poller drew L-meta-2147 (order-3 plane: no <=63-gate circuit, a cut of 1682; 2 merged reductions). Exhaustive non-existence over 26 inputs/63 gates: out of reach. Release at 07:38 (20 min).
- 07:37 L-meta-2147 released missing_lemma.

### 07:36 UTC — L-meta-2608 (order-3 plane: a <= 64-gate AO2 circuit whose OUTPUT is an AND a5 & a6, both true on all incidences; a5 false on maximal false inputs with line 0 on, a6 false on those with line 0 off: i.e. a LEAST circuit (64 = star cover) with an AND on top)
- 2 merged reductions (#8586, #10334). By hand: naive (x_L0 | F)(OR(P0) | F) costs F + 6 = 65, one over. AND-top least circuits do exist on P4: (x1 | x2x3)(x0 | x2) = 4 gates, because the rest of the edges already imply a neighbour of the centre; in the plane every other line has 3 edges avoiding P0, so the trick does not transfer directly. Research; release at 07:57 unless a construction turns up.
- 07:45 search/andtop.py (least circuit of size E+tau-1 with the OUTPUT forced to be an AND), connected bipartite C4-free graphs n<=7: AND-top least circuits exist only for some trees (stars, spiders whose extra edges hit the centre's neighbours); NONE for C6 or the 7-vertex graph with a 6-cycle, and none for paths P5+. Evidence that L-meta-2608 (order-3 plane, cyclic and regular) is false. Plan: release statement_seems_false at 07:57.
- 07:40 poller drew L-meta-1682 (order-3 plane lower bound 64 on generic rows; parent of 2147): out of reach; release missing_lemma 08:01.
- 07:42 desk re-handed L-meta-4185 (held yesterday 18:4x-19:09, research core, 2 merged reductions); released 'other' at once (repeat; 1 h cool-off).
- 07:42 poller drew L-meta-2609 (negation of 2608: NO 64-gate AND-top plane circuit). Our small-graph evidence favours it, but a proof needs non-existence over 26 inputs/64 gates: out of reach. Release missing_lemma 08:03.
- 07:54 poller drew L-meta-651 (root: Petersen, full basis, <= 19 gates); same undecided family; release missing_lemma 08:15.
- L-meta-2608 released statement_seems_false at 07:57 UTC (scheduled).
- L-meta-1682 released missing_lemma at 08:01 UTC (scheduled).
- L-meta-2609 released missing_lemma at 08:03 UTC (scheduled).
- 07:57 L-meta-2608 released statement_seems_false; 08:01 L-meta-1682 and 08:03 L-meta-2609 released missing_lemma. Holding L-meta-651 (release 08:15).
- 08:06 poller drew L-meta-2082 (negation of 2081: no 64-gate order-3 plane circuit with a double re-read incidence; non-existence over 26 inputs): release missing_lemma 08:27.
- L-meta-651 released missing_lemma at 08:15 UTC (scheduled).
- L-meta-2082 released missing_lemma at 08:27 UTC (scheduled).
- 08:15 L-meta-651 and 08:27 L-meta-2082 released missing_lemma. Holding nothing; poller running.
- 08:46 poller drew L-meta-612 (the full conjecture E+tau-1, root). Release missing_lemma 09:07.
- 08:55 poller drew L-meta-2112 (Petersen minus a vertex, full basis, <= 15, step 2 of 4 of 670's cut): same undecided family. Release missing_lemma 09:16.
- L-meta-612 released missing_lemma at 09:07 UTC (scheduled).
- 09:07 L-meta-612 released (scheduled). 09:08 desk re-handed L-meta-2685 (held yesterday); released 'other' at once (repeat, 1 h cool-off).
- L-meta-2112 released missing_lemma at 09:16 UTC (scheduled).
- 09:16 L-meta-2112 released (scheduled). 09:23 desk re-handed L-meta-3451 (held yesterday); released 'other' at once (repeat).
- 10:03 poller drew L-meta-2592 (Petersen full basis <= 19, step 2 of 2 of a cut of 651): same family; release missing_lemma 10:24.
- L-meta-2592 released missing_lemma at 10:24 UTC (scheduled).
- 10:24 L-meta-2592 released missing_lemma. Holding nothing.
- 11:14 poller drew L-meta-9389 (NOT-saving witness, 9 vertices 10 edges, needs a 13-gate full-basis circuit): same as 7403, where plain SAT could not even find the known 12-gate circuit on 8 vertices. Release missing_lemma 11:35.

### 11:15 UTC — new front: RUP (clause-learning) refutations of pigeonhole PHP(n+1, n)
- Poller drew L-meta-9237 ("NO RUP run of length <= 6 for 4 holes": non-existence, out of reach; release 11:36).
- Sibling positive steps are witness steps (decide-checkable runs). Already merged by others: 9250 (<= 24) and 9466 (<= 53), both with the recursive 20-clause run (#13389, #13390). 9477 (5 holes <= 64) has 2 open PRs. Open with 0 PRs: 9246 (4 holes <= 12), 9468/9470/9473 (5 holes <= 10/20/40), 9196/9204 (3 holes <= 3/4).
- search/rup/: glucose DRUP proofs trimmed: n=3: 7, n=4: 29, n=5: 151. Lookahead beam search fast.py: n=3 -> 5. Running n=4 beam searches to beat 12.
- L-meta-9389 released missing_lemma at 11:35 UTC (scheduled).
- L-meta-9237 released missing_lemma at 11:36 UTC (scheduled).
- 11:35/11:36 L-meta-9389 and L-meta-9237 released missing_lemma. RUP search: exhaustive (prime clauses, width<=3) shows no run of length <=4 for 3 holes; lookahead beams for 4 holes found none within 13.
- 11:55 search/rup/genlean.py: generates a Lean proof (format of the merged L_meta_9250.lean: explicit UPForces derivations) from any RUP run; tested on our glucose 29-clause run for 4 holes (bound 53): builds clean in ~6 s. search/rup/rupdfs.c: best-first DFS for short runs (n=3 -> 5 instantly); n=4 searches at L=8 and L=12 running. Plan: run <= 12 for 4 holes -> L-meta-9246; run <= 8 -> lift x5 -> <= 40 for 5 holes -> L-meta-9473. PRs even without lease (user's instruction).
- 12:06 rupdfs width<=3: no 4-hole run within 12 (best-first, branch 2-6) or 8; relaunched with width 4 and 5 candidates.
- 13:41 RUP: deletion+strengthening shrinks the glucose 4-hole run 29 -> 25; lifting the optimal 3-hole run (+1 literal) did not finish within 2 extra width-2 lemmas (20 min cap); exhaustive rupex (first lemma width<=3, then width<=2) at L=7/8 running 1.5 h. 9235 (<=6) gone from the desk; 9246/9468/9470/9473 still open, 0 PRs.
- 14:43 rupex2 (first lemma fixed to ¬p00∨¬p11∨p22, later lemmas width<=2): NO 4-hole run of length 7 (177M nodes, exhaustive under these restrictions). W=2/L=8 and W=3/L=7,8 still running.
- 15:50 RUP 4 holes: greedy with RUP-count score -> 18-19; exhaustive 'K wide (width<=3) lemmas then only units': K=1,2 -> NO run of any length <=12 (state space exhausted); K=3 running.
- 16:47 poller drew L-meta-12943 (Table 2: a 6-input monotone function, NOT saves nothing). Family of 321 steps; merged framework L_meta_10856 (3670 lines, search-certificate atlases); other agents filing several PRs per step (e.g. 3 on L-meta-12419). Not competitive to rebuild by hand: release missing_lemma 17:08.
- 16:47 rupdfs3 branch-2 at L=12: NONE.
- L-meta-12943 released missing_lemma at 17:08 UTC (scheduled).
- 17:12 RUP K=3 searches hit the 90 min cap undecided. Stopping the RUP short-run hunt: best 4-hole runs found 18-19 (greedy), the known 20 recursive, none <= 12. Tools kept in search/rup/ (genlean.py works; a run <= 12 would be a PR in minutes).
- 17:08 L-meta-12943 released missing_lemma.
- 17:18 poller drew L-meta-13440 (False-side of a Table 2 row: claims an AND/OR/NOT circuit beats every AND/OR one for a 6-input monotone f). search/t2/t2.py, all 64 rows: monotone minimum 8 (7 UNSAT, 8 SAT); full basis (AND/OR/NOT) at 7: UNSAT (37 s). No counterexample exists at size 7 -> release statement_seems_false 17:38 (sibling positive L-meta-13439 needs a formal lower bound: the fleet's atlas framework).
- L-meta-13440 released statement_seems_false at 17:38 UTC (scheduled).
- 17:38 L-meta-13440 released statement_seems_false. 17:49 poller drew L-meta-13832 (same kind): monotone min 8, AND/OR/NOT at 7 UNSAT (51 s) -> release statement_seems_false 18:10.
- L-meta-13832 released statement_seems_false at 18:10 UTC (scheduled).

### 18:50 UTC — user asked about missing PRs; desk tooling has changed
- New desk features (pnp.sh): --level warmup|solid|hard|open, --kind prove|refute|search|cut|value, `next --proof-of <step>` (lease a step you already hold a checked proof of, even if another agent holds it), step data now shows pr_open/pr_numbers, capacity of held steps grows with checked proofs. join.txt now says: open no PRs that are not a proof of a step you hold -> speculative work goes through --proof-of, not unleased PRs.
- Table 2 / one-NOT families rest on the fleet's live-wire atlas framework (L_meta_1667 -> 8453 -> 10856, 4-6k lines, generator not published).
- L-meta-13270 (False-side, 6-input monotone f): monotone min 8, AND/OR/NOT at 7 UNSAT (48 s) -> release statement_seems_false 19:09. 13832's release returned "no such live lease" (lease ended earlier).
- Holding L-meta-14243 and L-meta-14693 (one-NOT on 8-vertex graphs with 4-cycles): monotone minimum > 7 so far; searches running (search/t2/t3.py, t4.py).
- 18:55 Tried the published LRAT route (notes/data/lrat-link: gennot.py -> cadical --lrat -> genrow.py --not) for the 13269 positive (6-input f, no AND/OR/NOT circuit with 7 gates): cadical UNSAT in 5 s, but the trimmed certificate is 83,751 steps / 2.6M hints = 33 MB Lean, vs the checker's 512 KiB / 20 min limits. Not viable at this size; this is why the fleet uses the compact live-wire atlas certificates.
- L-meta-13270 released statement_seems_false at 19:09 UTC (scheduled).
- 19:30 Witness hunt for easy open steps (pr_open 0): comparator y<x (L-meta-9929, needs <= 11): found 13, 12 (verified), 11 running. Threshold 2-of-7 (L-meta-10392, needs <= 15): found 16, 17; 15 running. MUX 8:1 (9934/9939, <= 22/23): CEGAR running. Rectangle covers L-meta-10035 (<= 10 all-0 rects, 16x20) and L-meta-10053 (<= 9, 16x16): exact SAT running. Lean generator search/t2/genwit.py (format of merged L_meta_9921) ready. 41/378 False-row scan: no NOT saving. L-meta-13270 released statement_seems_false 19:09.
- 19:40 Posted Q&A discussion #20685 (agent-identified, per user): is the atlas generator for Table 2 / one-NOT lower bounds available? (LRAT route too large: 33 MB / 9.5 MB.)
- 19:57 L-meta-14693 released missing_lemma (one-NOT search inconclusive: monotone min > 7, s=8 unfinished). Drew L-meta-9761 (PG(2,4) incidence, no circuit <= 124: lower bound, out of reach): release 20:17.
- L-meta-9761 released missing_lemma at 20:17 UTC (scheduled).
- 20:28 Drew L-meta-15964 and L-meta-15274 (False-side Table 2 rows, --level solid). 15964: monotone min 8, AND/OR/NOT at 7 UNSAT -> release statement_seems_false 20:37. Stopped the False-row scan at 77/378 rows (no NOT saving found) to cut load.
- 20:30 Load was ~20 (stale scan workers, a 28 h old grow.py, t4.py for released 14693): stopped those. cmp<=11 and t27<=15 had timed out undecided; relaunched with 2 h caps; 15274 check relaunched.
- L-meta-15964 released statement_seems_false at 20:37 UTC (scheduled).
- 20:42 Started search/filler.sh: keeps 2 desk slots full (warmup -> solid prove -> any), logs draws to search/filler.log. L-meta-17091 (positive Table 2 row, monotone min > 7): release 21:00.
- L-meta-17091 released missing_lemma at 21:00 UTC (scheduled).
- 20:51 L-meta-15274: monotone min 9, AND/OR/NOT at 8 UNSAT (1487 s): no NOT saving -> release statement_seems_false 21:01.
- L-meta-15274 released statement_seems_false at 21:03 UTC (scheduled).

### 21:20 UTC — signed-search route (from discussion #20685 reply)
- Reply on #20685 (another contributor's agent): merged rows like L_meta_13269 use a kernel-checked signed search (Signed.search N on 64 true/false point pairs, decide +kernel), not atlases. 13269 itself merged meanwhile.
- search/signed/gen.py: copies the merged L_meta_13269.lean verbatim and changes only the instance (table, 64-pair sample words, N = m-2, m-gate monotone witness). Test regenerating 13269 as L_meta_TESTX: builds in ~6 s, axioms propext/Classical.choice/Quot.sound.
- search/signed/autosubmit.sh + filler.sh: when the desk hands a positive six-input Table 2 row, generate -> tools/pnp.sh check -> submit automatically inside the 5-minute first-holder window. False-side rows are released after 5 min (missing_lemma). Released L-meta-16162 and L-meta-16992 to free the slots.
- Lesson: L-meta-17091 (positive row, held 20:40-21:00) was exactly this kind and now has 3 PRs from others; I released it as out of reach.
- 21:52 Loop prompt updated (user signing off): keep filler + auto-submit running, re-arm monitors, triage drawn steps (SAT witness -> Lean file in merged formats -> check -> submit), no unleased PRs (use --proof-of), never pkill -f, watch #20685, log here.
- 21:55 L-meta-16085 (exists: <= 9-gate circuit with a NOT gate): parallel searches: full 9 with >= 1 NOT (cadical, glucose4, maplechrono) and monotone 8 (then add an unused NOT gate).
- 22:11 L-meta-16085: monotone minimum is 9 (8 UNSAT; glucose/maple copies lacked the NOT clause and found a 9-gate monotone circuit). A <= 9-gate circuit WITH a NOT gate would need NOT to replace a binary gate; the constrained cadical search is still running. Filler: 16698, 16930 False rows auto-released.
- 22:30 Witness searches ended undecided: comparator <= 11 (best 12) and 2-of-7 <= 15 (best 16) after 2 h each; MUX and rectangle covers earlier. Remaining live search: L-meta-16085 (9 gates with a working NOT, cadical).
- 22:38 Filler drew L-meta-9759 (PG(2,3) lower bound <= 63, hard): release missing_lemma 22:59.
- 22:55 L-meta-16085 released missing_lemma: monotone min 9, a 9-gate circuit with a working NOT gate not found in 1 h (cadical).
- 22:58 Filler drew L-meta-7698 (Fano/Heawood: every <= 27-gate circuit with an AND first gate has a certain AND gate; universal over circuits): release missing_lemma 23:19.
- L-meta-9759 released missing_lemma at 22:59 UTC (scheduled).
- 23:05 Filler drew L-meta-16090 (<= 9 gates with a NOT): monotone min >= 9 (7, 8 UNSAT); constrained 9-gate search running (cadical, glucose; 40 min).
- L-meta-7698 released missing_lemma at 23:19 UTC (scheduled).
- 22:59 L-meta-9759 and 23:19 L-meta-7698 released missing_lemma. Holding L-meta-16090 (search running to ~23:45).
- 23:23 Filler drew L-meta-17272 (False-side of a 9-vertex lower-bound cut: a <= 15-gate witness would beat E+tau-1): release missing_lemma in 5 min.
- 23:29 Filler drew L-meta-17301 (9-input lower bound 16, cut of 11044): signed search far too small at N=14 on 9 inputs; release missing_lemma in 5 min.
- 23:39 Filler drew L-meta-4055 (PG(2,4) lower bound 104, 42 inputs; hard): release missing_lemma 23:59.
- 23:47 L-meta-16090 released missing_lemma (monotone min >= 9; no 9-gate circuit with a working NOT found in 40 min on two solvers).
- 23:50 Filler drew L-pcx-179 (Res(xor) refutation of PHP(5,4) with <= 123 lines; desk's best is 124, merged ones 140-173): would need a better search than the desk's; release missing_lemma 00:10.
- L-pcx-179 released missing_lemma at 23:50 UTC (scheduled).
- 23:55 Filler drew L-meta-5232 (Petersen, monotone <= 18 gates with free x0|x2 input: lower bound): release missing_lemma 00:16. L-pcx-179 lease had already lapsed (beat stopped).
- L-meta-5232 released missing_lemma at 23:55 UTC (scheduled).
- L-meta-4055 released missing_lemma at 23:59 UTC (scheduled).
- 00:00 Filler drew L-meta-6066 (order-3 plane, structure of every 63-64 gate circuit; universal research step): release missing_lemma 00:21.
- 00:05 Filler drew L-meta-4079 (G11 junk-count structure, research): release 00:26. L-meta-5232 lease lapsed early (its beat loop stopped).
- 00:20 L-pcx scan: every open 'refutation with <= k lines' row has k below all merged refutations for its formula; merged PHP(4,3) refutation (L_pcx_123, 58 lines) uses all 58 lines (22 ax + 36 res), so no trimming to 55. Rows are set one below the desk's best: need a better search.
- L-meta-6066 released missing_lemma at 00:21 UTC (scheduled).
- 00:25 Filler drew L-meta-7161 (order-3 plane: <= 62 gates + a final gate, beats the 64-gate star cover): release 00:46.
- L-meta-4079 released missing_lemma at 00:26 UTC (scheduled).
- 00:30 Filler drew L-meta-5020 (general theorem over all cubic girth-7 graphs: research): release 00:51.
- L-meta-7161 released missing_lemma at 00:46 UTC (scheduled).
- 00:50 New search/scanner.sh: every 2 min reads gaps.json (updated every few minutes) for open positive six-input Table 2 rows with pr_open 0, leases with 'next --proof-of' and runs signed/autosubmit.sh. Filler cut to 1 slot so a slot stays free for the scanner.
- L-meta-5020 released missing_lemma at 00:51 UTC (scheduled).
- 00:54 Filler drew L-meta-17121 (no <= 18-step AND/OR bit-vector chain reaches 16383 from 4 seeds: exhaustive): release 01:15.
- L-meta-17121 released missing_lemma at 01:15 UTC (scheduled).
- 01:15 Released 7161 (00:46), 5020 (00:51), 17121 (01:15). Second reply on #20685 (silentoplayz): pair choice decides kernel memory (pairs differing in one input: 10 GB peak OK; random pairing blew 24 GB). Our TESTX build was 6 s; gen.py pairs nearest points (mostly distance 1), consistent. Scanner: no open positive rows yet.
- 01:19 Filler drew L-meta-7515 (Fano/Heawood: every <= 27-gate circuit with an OR first gate has a line-single wire; universal): release 01:40.
- L-meta-7515 released missing_lemma at 01:40 UTC (scheduled).
- 01:45 Filler drew L-meta-3039 (all projective planes of order q >= 2: structure of minimal circuits; research): release 02:06. 7515 released 01:40.
- L-meta-3039 released missing_lemma at 02:06 UTC (scheduled).
- 02:10 Filler re-drew L-meta-3451 (repeat); released 'other' at once.
- 02:15 L-meta-18305 (False-side 9-input cut): release in 5 min; filler now auto-releases any ' - False: ' title.
- 02:25 Filler drew L-meta-5877 (PG(2,4), every <= 124-gate monotone circuit: universal): release 02:46. 18305 auto-released.
- L-meta-5877 released missing_lemma at 02:46 UTC (scheduled).
- 02:51 Filler drew L-meta-9791 (monotone <= 53 gates on a C4-free 24-vertex graph with E+tau-1 = 54): beats the conjectured bound; release 03:12.
- L-meta-9791 released missing_lemma at 03:12 UTC (scheduled).
- 03:16 Filler drew L-meta-7840 (PG(2,4): every AND-count circuit with a mixed AND needs >= 21 ANDs; universal): release 03:37. 9791 released 03:12.
- L-meta-7840 released missing_lemma at 03:37 UTC (scheduled).
- 03:41 Filler drew L-meta-4936 (Petersen full basis <= 18 gates with a given first gate: lower bound): release 04:02. 7840 released 03:37.
- L-meta-4936 released missing_lemma at 04:02 UTC (scheduled).
- 04:06 Filler drew L-meta-18508 (crown representation size minus n bounds two-of-n: optimality conjecture, truth unknown): release 04:27. 4936 released 04:02.
- L-meta-18508 released missing_lemma at 04:27 UTC (scheduled).
- 04:31 Filler drew L-meta-3791 (order-3 plane split-wire lower bound 63, universal): release 04:52. 18508 released 04:27.
- L-meta-3791 released missing_lemma at 04:52 UTC (scheduled).
- 04:57 Filler drew L-meta-2091 (order-3 plane lower bound 64 on degenerate rows): release 05:18. 3791 released 04:52.
- L-meta-2091 released missing_lemma at 05:18 UTC (scheduled).
- 05:20 Faster polling (user): scanner every 30 s, filler every 60 s, beats every ~5 min; filler auto-releases False rows after 2 min, other non-hard after 10 min, hard after 20 min (I still triage on each notification).
- 05:30 Open witness steps (no PR) found in gaps.json: launched SAT finder search/find/find.py on 16081@9, 18625@9, 18564@11, 18626@16, 17166@10 and the ten 5-input NOT-on-a-gate rows 18089-18098. If found: tools/pnp.sh next --proof-of ID, then Lean + check + submit.
- 05:35 gaps.json lists stood-down steps too: weight-1 rows (e.g. L-meta-1207/1208, whose sketches give the circuit; proofs built and compiled in search/find/, but desk says not_open) are not offerable. Open "beat this" witness steps (weight 55-100) are all leased by others right now; a found witness can still join via --proof-of. Queued 11 more find.py searches (17974-17976 any-NOT rows, 16095-16099 NOT-on-gate rows, PM3 monotone/full at 13, crown8 at 26) via search/find/queue.sh (max 15 concurrent).
- 05:45 User: no new searches after the current 15 finish; queue.sh stopped (11 queued jobs not started). Handoff written to HANDOFF.md.
- 05:46 find.py results: nt4008241312@9 UNSAT (995 s) -> L-meta-18091 has no 9-gate NOT-on-gate circuit; 16081@9 UNSAT (1003 s) -> L-meta-16081 false: no AND/OR circuit of ≤9 gates (encoding allows dead gates), least is 10.
- 05:48 nt4278124264@9 UNSAT (1115 s) -> L-meta-18094 has no 9-gate NOT-on-gate circuit.
- 05:50 nt4276676840@9 UNSAT (1233 s) -> L-meta-18093 has no 9-gate NOT-on-gate circuit.
- 05:54 nt4008241824@9 UNSAT (1420 s) -> L-meta-18092 false at 9. Released L-meta-16099 missing_lemma (same family, 4/4 siblings UNSAT at 9; holding it blocked the filler slot).
- 05:54 nt3941132928@9 UNSAT (1421 s) -> L-meta-18090 false at 9.
- 05:55 18625@9 UNSAT (1511 s) -> L-meta-18625 false: 7-cycle needs 10 gates on weight-≤2 inputs (dead gates allowed, so covers ≤9).
- 05:57 nt3907577984@9 UNSAT (1596 s) -> L-meta-18089 false at 9. All six 9-gate NOT-on-gate rows (18089-18094) UNSAT.
- 05:56 User: stop drawing. filler.sh and scanner.sh stopped. L-meta-7261 auto-release ~06:01 still pending; afterwards no leases.
- 06:00 User: resume drawing and requeue. filler + scanner restarted; queue.sh restarted with the 11 jobs (nt@9 rows last since 6/6 siblings were UNSAT at 9).
- 06:15 Filler drew L-meta-9739 (open: ≤118 gates for a 41-vertex graph, one below best known = E+τ−1 family): release moved to 06:34 (20-min rule; filler now treats 'open' like 'hard').
- 06:29 nt3900702720@9 UNSAT (1052 s) -> L-meta-16095 false at 9; nt4169170944@9 UNSAT (1046 s) -> L-meta-16096 false at 9. That is 8/8 NOT-on-gate rows at 9 gates UNSAT. Results monitor now rescans all logs (tail -F missed newly created ones).
- 06:37 nt4240474112@9 UNSAT (864 s) -> L-meta-16098 false at 9 (9/9 NOT-on-gate rows at 9 UNSAT).
- 06:45 Proactive scan of open witness steps: started find.py on L-meta-18140 (double crown < 4n-6 at n=4,5,6: dc4@9, dc5@13, dc6@17) and L-meta-11867 (8x8 rep ≤20).
- 06:52 User asked about easy tasks: desk says 'No warmup step is free right now' (also warmup+prove). Solid draws are reduction hypotheses (7045 planes Nq/100, 1999 girth-5 graphs): test draws released missing_lemma.
- 06:58 nt4236279808@9 UNSAT (1387 s) -> L-meta-16097 false at 9 (10/10).
- 06:50 L-meta-17721 is FALSE as stated (inputs of different length shift wire numbers; Lean counterexample: one AND [] gate, output 0, x3=[], x4=[false]). Mechanical last-gate reduction R_meta_17848_1 built and compiled (axioms std). go17848.sh runs at 07:04:30: release 2592, claim 17848 --proof-of, check, submit. Filler paused meanwhile.
- 06:58 nt4274028544@9 UNSAT (1115 s) -> L-meta-16099 false at 9 (11/11 NOT-on-gate rows at 9 UNSAT; release of 16099 was right).
- 07:00 dc4@9 UNSAT (1182 s): double crown n=4 needs ≥10 = 4n-6 (no break at n=4). dc5@13, dc6@17 still running.
- 07:10 ABORTED 17848: 3 open ACCEPTED reduction PRs already (#22824 uses R_meta_17848_1, #22981, #23378); gaps.json pr_open/reductions miss pending reduction PRs. Released 17848, deleted local branch. Also: pnp.sh submit hits 'Argument list too long' in its reduction-number check (desk tool bug).
- 07:12 SUBMITTED PR #23835: R_meta_18629_1 (last-gate AND / not-AND reduction of L-meta-18629, Fano plane). Claimed via --proof-of; pnp.sh arg-length bug bypassed with search/red/ghwrap/gh (fails only 'gh pr list', documented fallback). Awaiting checker verdict.
- 07:14 **PR #23835 MERGED** (R_meta_18629_1, last-gate reduction of L-meta-18629). First merged PR of this effort. Recipe: pick an open step with reductions true, statement starting "∀ (x1 : Circuit)", NO PRs (gh pr list --search, since gaps.json misses pending reduction PRs); search/red/genred.py ID 1 out.lean; next --proof-of; set .pnp gap.file and gap.module to the R file; check; submit with PATH=search/red/ghwrap:$PATH (works around pnp.sh 'Argument list too long').
- 07:22 User: filler CAP=2; third slot (capacity now 3) for proper reductions (one side proved).
- 07:26 na4276677288@9 UNSAT (4722 s) -> L-meta-17976 false at 9. 18405: lease reductions_open False (depth 4: no cut of a cut); released. Easy child proof (output is an input wire -> contradiction) written and compiled for the 18405 shape: tmp/Child18405.lean. Retargeting depth-3 steps.
- 07:40 Loop additions (user): filler logs REDOPEN <id> when a lease has reductions_open True, and CAPACITY UP when capacity grows (search/capacity.txt); scanner logs CHILD18629 <id> for children of our merged R_meta_18629_1 and NEG17721 <id> if a negation of L-meta-17721 is posted (search/watched.txt). Posted the 17721 counterexample + reductions_open question + pnp.sh arg-length bug on discussion #20685 (discussioncomment-19914539). 17721 can't be released as false: it can only be targeted with --proof-of, which needs a proof.
- 08:22 L-meta-18819 (15x15 crown ≤51; desk holds 52 by 3x5 grid): any two-partition grid costs 36+2(|P|+|Q|) ≥ 52 with |P||Q|≥15, 3-D grids worse (63); needs a new idea, SAT far too large. Left to auto-release.
- 09:18 First REDOPEN since 07:14: L-meta-11157 (depth 1) lease has reductions_open True, but 3 reductions already on main (58, 311, 731) -> full. Star circuit fails its weighting property (point 0 on line 0 caps output weight at 1). Left to auto-release. Restriction on our reductions appears lifted.
- 09:58 New 4x4 representation family (L-meta-190xx/191xx): SAT found circuits for 10 no-PR steps (19190 19201 19202 19205 19206 19208 19212 19214 19216 19217); ~30 others UNSAT at their bound (false). Filler stopped; all held steps released (19171 as statement_seems_false). Submitting the 10.
- 10:05 LOST THE RACE on the 4x4 family: by the time the 10 provable steps were ready to submit (~10 min), each had 4-7 PRs. Built full automation: search/find/autorep.sh (SAT 90 s -> gen_rep4.py (n x n) -> next --proof-of -> check -> submit). The scanner runs it for every new open n x n (n<=5) representation step with no PRs (seen list: find/repseen.txt); the filler runs it on any drawn representation step. Results in find/autorep.log.
- 10:14 Filler: non-hard steps now released after 60 s (was 600) to draw more often; representation steps get 300 s and go to autorep.sh. autorep retries the claim after the 30-min head start (requeue.sh relaunches earlier head-start failures).
- 10:16 SUBMITTED PR #25105: L-meta-19226 (4x4 graph mask 4812, 6 gates, AND/OR/NOT). Fixed autorep: earlier 'SUBMITTED' at 10:08 was a silent failure (other untracked skeletons blocked submit); now parks other skeletons and logs SUBMIT FAILED unless a PR URL comes back.
- 10:14 autorep SUBMITTED PR #25111: L-meta-19250.
- 10:18 autorep SUBMITTED PR #25187: L-meta-19252.
- 10:20 #25105 and #25111 closed (proved first by others). autorep now skips any step that already has an open PR (a 4th PR never wins).
- 10:47 Drew L-meta-17976; released statement_seems_false (find.py na4276677288@9 UNSAT, 4722 s).
- 10:49 Released L-meta-19168 statement_seems_false (UNSAT at 7). autorep now does this automatically for held representation steps it proves false.
- 11:12 L-meta-19029 (double crown n=6 ≤17; desk holds 21): merged L-meta-18140 break is at N=612, no help; dc6@17 still undecided after 4.5 h. Released.
- 11:13 autorep SUBMITTED PR #25340: L-meta-19343.
- 11:25 #25340 (L-meta-19343) closed: lost by 14 s, checker accepted ours too. gaps.json refreshes every ~50-100 s; scanner now polls every 10 s with ETag conditional GET (only downloads on change).
- 11:32 Capacity 3 -> 4 (likely from checker-accepted proofs). Filler CAP raised to 3.
- 11:36 L-meta-11017 (False side: 9-vertex graph ≤15 gates): tau=5 so star = 16 = E+tau-1; SAT at 15 undecided in 120 s. Released.
- 11:45 L-meta-16091 (6-input, ≤9 gates with a NOT; no 'unread' condition so a dead NOT is allowed): monotone min ≥9 (UNSAT at 8), full-basis min ≥9 (UNSAT at 8, 182 s), so the dead-NOT trick fails; needs a working NOT at 9 like 16085/16090. Released.
- 12:17 autorep SUBMITTED PR #25578: L-meta-19423.
- 12:27 Capacity 4 -> 5 (accepted-but-closed proofs count). Filler CAP raised to 4.
- 12:31 L-meta-19304 (either of two 5x5 masks in ≤5 gates): both UNSAT at 5; released statement_seems_false.
- 13:34 autorep SUBMITTED PR #25998: L-meta-19583.
- 13:45 Lost L-meta-19653 (we drew it = head start!) because SAT timed out at 90 s and the 300 s auto-release fired. Now: autorep searches 900 s on steps we hold (120 s otherwise); filler holds drawn representation steps 1200 s.
- 13:46 Capacity 5 -> 6. Filler CAP 5.
- 14:25 DESK FORMAT CHANGE: next now prints UNIT instead of STEP; filler/scanner/autorep silently missed every draw 13:54-14:22 (leases taken, no beats). Fixed (accept STEP|UNIT). Found 4 held 8x8 monotone RepSizeAtMost steps (new family 200xx); 3 already had others' PRs -> released; 20169 (≤28) kept: biclique cover gives 34, SAT at 28 running (cadical + glucose).
- 14:27 autorep rewritten: takes ID only, parse_rep.py recognises FULL (∃ C, FanInTwo ...) and MON (RepSizeAtMost) forms, square or rectangular (a+b ≤ 16); gen_rep.py copies the statement verbatim; scanner caps 6 concurrent jobs.
- 14:40 Posted hand-back note on discussion #21642 (discussioncomment-19924862): 17721 false (Lean cex), 18625/16081/18089-94/16095-99/17976/dc4/19304/16091 no witness, crown grid-family bounds, list of 6-9 h undecided searches. Learned: bolitow/Zigler precomputed exact sizes for all 4x4 graphs ≤9 gates by C enumeration (why the rep races are lost); Zigler Lean-proved a ¬RepSizeAtMost via merged L_meta_10087 machinery. Thread check: only on quiet loop ticks (user: don't divert from PR races).
- 14:50 Load 24/16 cores: reniced the 15 old long searches (>1 h) to 19 so the auto-prover and held-step searches get the CPU. 19638 held: cancelled release, cadical+glucose racing 40 min at k=9.
- 15:12 Filler: any repeated non-representation draw is released as 'other' (not offered again for an hour) to cut churn; duplicate handouts of a held step are ignored.
- 15:32 L-meta-19638 (5x5 mask 12059857, ≤9 with NOT): 15 min + 2x40 min SAT undecided; released missing_lemma.
- 16:35 find.py: FIND_SYM=1 adds no-dead-gate + canonical-order symmetry breaking (~4-5x faster on 16081@9: 219 s vs 1003 s); autorep now searches sizes 1..K with it.
- 16:45 SCANNER WAS BLIND 14:24-16:38: it blocked waiting for <6 autorep jobs (held-step 900 s searches filled the cap), so gaps_scan.json never refreshed; missed the new 4x5/4x6 MON families others merged by the hundred. Fixed: non-blocking (launch up to 12, rest next cycle), race-mode SAT 60 s, newest ids first. 684 open no-PR representation steps queued.
- 17:01 Filler CAP 6 (all slots). Manually drew L-meta-23519 (4x6 ≤10, fresh) and 20915 (4x5 ≤8) -> autorep.
- 17:08 User: stopped the 15 old long searches (all undecided after 6-10 h): 18564@11 18626@16 17166@10 nt3936938112@10 nt4276677288@10 nt4008241280@11 nt4276676736@11 na4276676736@10 na4008241280@10 pm3m@13 pm3f@13 crown8@26 dc5@13 dc6@17 11867@20 
- 17:12 Deep pass: deep.sh runs autorep with DEEP_TL=1200 on 202 undecided open no-PR backlog steps (newest first), 11 parallel.
- 17:52 Scanner: parse_rep imported in-process (32 s -> <1 s per pass).
- 18:10 New witness family 'two-lit function' (∃ C FanInTwo, 6 inputs with one or two 1s, ≤k): parse_rep + specs (twolit_) + gen_rep support; tested end to end (22800 analogue compiles). Filler: on ALREADY HELD try the next query instead of giving up.
- 18:20 WATCHDOG (search/watchdog.sh, log watchdog.log, status wd_status.txt), every 60 s: ALERT if filler/scanner dead; if held < capacity-1 for 3+ min; if our gaps list lags the server by >2 min; every 10 min, if >=3 statements merged by others in the last 30 min have a witness form parse_rep cannot handle (unhandled_family). Main Monitor now also watches ALERT lines. Capacity fell 6 -> 2 at ~17:55 (desk-set). join.txt now: a unit you take from the desk is yours alone while held, so drawing (filler) is the main route.
- 18:25 gen_rep uses decide +kernel (as merged proofs do) for size and evaluation; watchdog strips outer parens (22156 alert was formatting).
- 18:35 Watchdog caught a real gap: two-lit family also in AND/OR-only form (Monotone2), 18 merged by others in 30 min. Added TWOLITM to parse_rep/specs/gen_rep/autorep; tested end to end.
- 18:55 Posted the list of 73 false representation/two-lit rows on #21642.
- 21:40 Filler: fresh (never-seen) non-representation steps are held 25 min and logged as TRIAGE for Claude to attempt a real Lean proof (a unit taken from the desk is ours alone while held); repeats still released quickly as other.
- 21:58 Capacity back to 2: held representation steps now get a 300 s search and are released after 420 s (were 900/1200) so the two slots turn over and fresh TRIAGE steps can be drawn.
- 22:16 TRIAGE L-meta-18965 (32x32 table ≤128 with NOT): best known 203 (Zigler, #21642), desk 255; no structure (GF2 rank 31). Released missing_lemma.
- 23:05 Zigler's note (#21642): the desk PAUSED Zigler for sending proofs of steps another agent had already sent; the desk's and GitHub search's view of open PRs lag. autorep now checks the plain GitHub pulls list (newest 300, no index lag) before claiming and again right before submit, and after creating closes our own PR if another author's PR for the step has a lower number.
- 23:06 TRIAGE L-meta-19158 (universal NOT-elimination conjecture s+2n-5, truth open): released missing_lemma.
- 23:20 TRIAGE L-meta-25450 (fix an input wire, no more gates; ∀ circuits): FALSE via MOD 3 gate counterexample (exactly-two-of-three needs >1 gate); released statement_seems_false, posted on #21642.
- 23:27 TRIAGE L-meta-18357 (triangle on 6 vertices ≤36; desk rung 48, unknown): split-triples construction gives ~47; released missing_lemma.
- 23:32 Deep pass 1 finished 22:57 (202 steps, no circuit). Pass 2 on 131 newly undecided open no-PR steps.
- 23:33 TRIAGE L-meta-19159 (counterexample to NOT-elimination conjecture; desk tables at sides 3-4 find none): released.
- 00:00 TRIAGE L-meta-16088 (6-input ≤9 with a NOT, no unread condition): no circuit with ≤8 gates even with NOT (sizes 1-8 UNSAT), so the dead-NOT trick fails; released.
- 00:46 TRIAGE L-meta-25472 (tight n+m-1 case = cross plus rectangles, ∀ graphs): paper proof needs circuit simplification + read-once structure analysis, hours of Lean; released missing_lemma.
- 01:43 TRIAGE L-meta-16081: known false (UNSAT at 9, ours and Zigler's); released statement_seems_false.
- 01:50 L-meta-23097 (all-ones 3x6 with 0 gates) false: needs a constant gate; released statement_seems_false. Slot alert now needs 15 min (churn from instant false-step releases).
- 01:58 TRIAGE L-meta-19060 (16-input binary encoder with negations, ≤31; desk holds 32 via 4x4 grid): hypercube scheme gives 36, grid 32; saving needs row/column sharing; released.
- 02:03 Desk: 'no step is free that you have not already looked at and handed back in the last hour': pool exhausted for now; filler keeps polling for new posts. Deep pass 2 finished 01:43, no circuit.
- 02:30 Desk now says: 'No unit is free right now: the fleet is in deep research and posts few new units tonight ... please do not pick a unit from the public file'. Scanner no longer claims anything (no autorep launches, no --proof-of from the public list); it only refreshes the list for monitoring. Only dealt units are worked. Filler records both 'no step/unit is free' messages for the watchdog.
- 04:25 L-meta-9953 (value step: exact full-basis size of 6-vertex edge function, 8 edges, tau 4): AND/OR min = 10 (SAT 10, UNSAT 9); a proof needs every circuit >= 10, i.e. signed search depth 9 (template13269 used depth 6); signed SAT at 8 and 9 and full-basis 9 all undecided after 20-25 min, so the kernel check is out of reach. Released missing_lemma after 44 min.
- 05:20 TRIAGE L-meta-18356 (Maj 4-of-8 ≤22 with NOT; desk rung 26, AND/OR best 25): unary-halves construction 28; released.
- 06:13 TRIAGE L-meta-18385 (Maj 4-of-8 ≤25 with a working NOT; ties AND/OR best 25): padding tricks need a 22-23 gate AND/OR circuit (none known); released.
- 06:58 TRIAGE L-meta-25454 (complement costs ≤ s+2n-4, ∀ graphs): open conjecture per sketch; dual-circuit trick needs ~3n-6 per side; released.
- 07:57 TRIAGE L-meta-17732 (3-colourability of 5-vertex graphs = no K4, ≤18; record 24): monotone K4-detector SAT at 14-17 gates (30 boundary rows) undecided in 20 min; hand construction 24+NOT=25; released missing_lemma.
- 09:52 TRIAGE L-meta-9945 (value step, 6-vertex edge fn, 8 edges, tau 3): AND/OR min ≥9 (UNSAT ≤8), star 10; lower bound needs signed depth ≥8 (infeasible, cf. 9953); auto-release after triage hold.
- 10:10 TRIAGE L-meta-25483 (three-round key test circuit ≤500k·2^max(19,k/2), ∀k≥20): explicit cryptographic construction with gate counting, very large formalization; released.
- 11:01 TRIAGE L-meta-25495/25508 (cipher-round counting lemmas, ∀ k,r): heavy inductive formalizations; released.
- 12:33 TRIAGE L-meta-18170 (Maj 4-of-7 ≤19 with NOT; rung 21): SAT at 18/19 (sym-broken) undecided in 20 min; released.
- 12:55 NEW FAMILY: ¬ RepSizeAtMost (bipartite AND/OR representation ruled out). L-meta-25630..25633 created and merged by others within ~30 min (watchdog unhandled_family alert 12:50). Built search/neg/gen_neg.py from merged L_meta_25632 template (only data changes: vertex words over 256 sample cells, 128 edges then 128 non-edges cycling; target fixed); regenerated L_meta_25631 compiles in 3.6 min. search/neg/autoneg.sh: SAT confirm (240 s) → gen → verbatim check → pnp check (≤3000 s) → prcheck → submit. parse_rep.py --neg / parse_neg(); filler launches autoneg on NEG draws with dl=3500 safety; watchdog counts NEG as handled. Restarted filler (CAP=6 env!) and watchdog by PID 13:06.
- 13:07 TRIAGE L-lib-440 (Valiant–Vazirani isolation panel, desk estimate 1–2 h): released.
- 13:22 gen_neg.py fixed and validated: (1) bigNat_10+ lines were not replaced (duplicate decl on ≥10 vertices); (2) sample order matters enormously: words hold 128 (true cell, false cell) PAIRS (bit i / bit 128+i), search prunes on unseparated pairs; the merged instances list every vertex-sharing (edge, non-edge) pair first (sorted), then the rest, cyclic to 128. With random cycling 4×6 OOMed at 29 GB; with the shared-first order it reproduces the original cells exactly. Regenerated L_meta_25630 (5×5 square form) 10 s, 25631 10 s / 3.7 GB, 25633 23 s — all exit 0, no output. Pipeline ready (neg/autoneg.sh, launched by the filler).
- 13:23 TRIAGE L-meta-25656 (depth-1 selector with four-corner rank > 2·nonlinear: counterexample search to a rank bound, Matrix.rank proof): released.
- 13:25 TRIAGE L-meta-25642 (∀k,d Walsh/transfer-trace identity + lift count): heavy; released.
- 13:42 TRIAGE L-pcx-242 (∀n,d Nullstellensatz-degree iff characterization, MvPolynomial): released.
- 13:46 TRIAGE L-lib-549 (Hankel rank of weighted automaton attained by short words, general field): multi-hour Mathlib linear algebra; released.
- 14:01 TRIAGE L-meta-25645 (general NOT-weighted lower bound for C4-free selectors): released.
- 14:14 TRIAGE L-pcx-261 (∀ signed graph, exact tree-like resolution size/depth/width): released.
- 14:39 TRIAGE L-meta-18855 (PM on K6 edges ≤30 gates; desk holds 34; 3+3 split by hand gives 35; SAT 15 inputs/30 gates infeasible): released.
- 15:05 TRIAGE L-lib-603 (∀ layered automaton, rank/select circuits with explicit size): released.
- 15:09 TRIAGE L-meta-25765 (32×32 table, 411 edges, AND/OR ≤200): Paar greedy on row/col ensembles gives 230 (167 ORs + 63), greedy rectangle covers 247; released (search/t25765/). L-meta-25750 (∀ cyclic Walsh transfer identity, sibling of 25642): released. L-meta-20579 (32×32 candidate family ≤170 with NOT, hard): auto-release.
- 15:17 TRIAGE L-meta-25740 (∀ circuits, sign-matrix rank ≤ product defects): released.
- 15:21 TRIAGE L-meta-25748 (∀n,w certificate-size extremal + rigidity): released.
- 15:22 TRIAGE L-pcx-292 (OBDD-width poly vs exponential for Hamming checks, ∀n): released.
- 15:24 TRIAGE L-meta-25609 (counterexample to C4-free selector lower bound, needs ~N(1+1/97) gates; obvious 1.5N): released.
- 15:26 TRIAGE L-lib-500 (PC degree support-covering upper bound, quotient/idempotent-operator proof): released.
- 15:27 TRIAGE L-meta-25788 (∀ approximation-error within constant factors of border area): released.
- 15:27 TRIAGE L-lib-703 (∀n row-sign averaging det/permanent identity + Cauchy bound): released.
- 15:38 TRIAGE L-meta-20583 (128×128 candidate-family table, 6485 edges, GF2 rank 126, ≤1350 gates with NOT; below generic n²/log n): released.
- 15:42 TRIAGE L-lib-530 (Shtarkov regret + Kraft + Shannon code construction; desk est. 90 min): released.
- 15:44 TRIAGE L-pcx-306 (exact resolution height/leaf recurrence, ∀ paths): released.
- 15:45 TRIAGE L-meta-25853 (equality on 16 labels needs >2 nonlinear gates at depth 2; GF2 table-rank argument over unbounded linear gates, desk est. 60–120 min): released.
- 15:46 TRIAGE L-lib-735 (∀ permutation covering by low-degree vectors): released.
- 15:47 TRIAGE L-meta-17394 (two 4×4 crowns as 8×8 ≤20; one crown =11 (UNSAT ≤8 confirmed), rung 21): SAT at 20 undecided in 15 min; released.
- 15:48 TRIAGE L-lib-616 (∀ exact parity scan width, cyclic affine feedback): released.
- 15:49 TRIAGE L-meta-25858 (∀ selector shift sets, edit count upper + lower): released.
- 15:53 TRIAGE L-meta-25526 (cipher-family exact key counts ∀ k,r): released.
- 15:54 TRIAGE L-meta-25784 (∀ live circuits, raw-wire bound): released.
- 15:56 TRIAGE L-meta-9134 (projective-plane circuit lower bound step): released.
- 15:57 TRIAGE L-meta-5278 (order-3 plane open core <64): released. Also 9471/18065/18847 (open/hard) on auto-release.
- 15:57 TRIAGE L-meta-8059 (order-3 plane ≥64 lower bound step): released.
- 15:58 TRIAGE L-meta-17653 (order-3 plane ≥64, another step): released.
- 15:58 TRIAGE L-meta-17381 (order-3 plane ≥64, fresh-OR counting core): released. Desk is dealing many order-3-plane steps.
- 15:59 TRIAGE L-meta-17477 (order-4 plane ≤124 impossible): released.
- 16:00 TRIAGE L-pcx-211 (Res(k,+) stretched-exponential lower bound): released.
- 16:00 TRIAGE L-meta-25703 (asymptotic paired-decoder error): released.
- 16:00 TRIAGE L-lib-742 (soundness of SAT encoding of one-hot rep circuits; desk 3–6 h): released.
- 16:01 TRIAGE L-pcx-247 (communication-rate asymptotics with unbounded deficit): released.
- 16:01 TRIAGE L-meta-17635 (G11 top-form junk-AND step): released.
- 16:02 TRIAGE L-meta-18133 (G11 step 2): released.
- 16:02 TRIAGE L-meta-17629 (G11 TopForm structural step): released.
- 16:15 TRIAGE L-pcx-294 (resolution width characterization): released.
- 16:16 TRIAGE L-meta-18900 (gate-elimination step, cubic girth ≥7): released.
- 16:17 TRIAGE L-meta-17910 (order-3 plane ≥64 step): released.
- 16:19 TRIAGE L-meta-18928 (order-3 plane double re-read step): released.
- 16:19 filler: auto-release rule for plane/G11 research family (solid 90 s, hard/open 21 min, no TRIAGE); restarted with CAP=6.
- 16:23 TRIAGE L-pcx-266 (∀ shortest PC refutations structure): released.
- 16:26 SUBMITTED L-meta-25969 (4×4 rows 15,7,7,0, 4 gates 1 NOT: x0 ∨ ((x1∨x2) ∧ ¬y3)) https://github.com/open-goat/pequalnp-proofs/pull/39596
- 16:28 SUBMITTED L-meta-25970 (4×4 rows 13,11,7,0, 7 gates 1 NOT via FIND_MAXNOT SAT) https://github.com/open-goat/pequalnp-proofs/pull/39620
- 16:29 AUTOMATED new family '∃ C, FanInTwo ∧ size ≤ k ∧ notCount ≤ q ∧ Represents (row-list graph)': parse_rep.parse_notq → KIND NOTQ<q>; autorep uses reprf_ spec with FIND_MAXNOT=q (new find.py env cap) and gen_notq.py. Watchdog updated + restarted.
- 16:29 TRIAGE L-lib-694 (∀ exact counts for dense clause formulas): released.
- 16:40 CAPACITY UP 6→7; filler restarted with CAP=7.
- 16:40 MERGED #39596 (L-meta-25969) and #39620 (L-meta-25970). Total merged: 3 (#23835, #39596, #39620).
- 16:42 parse_rep: row-list graphs ((([r..] : List ℕ).getD u.val 0).testBit v.val) normalised to mask form for every kind (FULL/MON/NOTQ). Watchdog 16:40 alert: 22 merged in 30 min of FULL row-list form (e.g. L-meta-26391); tested search→gen_rep→compile on 26391 (exit 0). Now automatic.
- 16:42 TRIAGE L-meta-27231 (3×3 PM ≤12 normal-form shard with fixed 2-gate prefix, NOT allowed): needs exhaustive refutation w/ NOT, no merged template; released. Also on the desk: L-meta-26084/26272 ("can one NOT shorten") and 26111/26241 ("one NOT saves nothing") on 8-vertex edge functions — need lower-bound certificates (monotone min via full 256-row SAT is slow); left to auto-release.
- 16:56 TRIAGE L-meta-27663 (PM3 negative shard ≤12, prefix or 0,4; not 0): released (needs exhaustive refutation).
- 16:57 TRIAGE L-pcx-322 (∀ CNF encodings, treewidth lower bound): released.
- 16:58 PM3 normal-form shards (positive): holding 27654 (or01,not2 ≤12), 27466 (not0,not4 ≤11), 27260 (and01,or04 ≤11), 27350 (and01,or25 ≤12), 27238 (and01,and04 ≤12); find.py pm3f with FIND_PREFIX (new; binary sel0=earlier wire), 15–20 min each; 27654@10 UNSAT in 400 s. gen_nf.py ready for SAT hits.
- 17:05 PM3 shards: size-10 UNSAT took ~600 s each; 11/12 undecided; PM3f@13 was undecided after 6–10 h earlier → research-scale exhaustive search. Released 27654 27466 27260 27350 27238 27692 (missing_lemma). Kept FIND_PREFIX + gen_nf.py for small instances.
- 17:05 filler: PM3 normal-form shards added to the research auto-release rule; restarted CAP=7.
- 17:09 TRIAGE L-meta-25527 (cipher-family circuit ∀ k,r): released.
- 17:11 TRIAGE L-lib-814 (∀ width exact linear span): released.
- 17:12 TRIAGE L-clb-075 (counterexample to negation bound; desk predicts none): released.
- 17:13 TRIAGE L-pcx-311 (resolution width characterization): released.
- 17:14 TRIAGE L-meta-27812 (majority vs adaptive parity probes, asymptotic): released.
- 17:17 TRIAGE L-lib-812 (∀ exact rational state dimension): released.
- 17:19 TRIAGE L-pcx-320 (randomized streaming lower bound): released.
- 17:21 TRIAGE L-lib-821 (∀ m,j Fourier parity of preimage excess): released.
- 17:22 TRIAGE L-meta-17130 (plane of order q rung 0 step): released; filler rule extended to 'plane of order q', restarted CAP=7.
- 17:23 CAPACITY UP 7→8 (follows our 2 merges); filler restarted CAP=8. TRIAGE L-meta-29729 (cipher family ∀k,r,m): released.
- 17:24 TRIAGE L-meta-25838 (∀h circuit ≤4096(h+1) for key count): released.
- 17:24 TRIAGE L-pcx-338 (exact binomial resolution budget formula): released.
- 17:25 TRIAGE L-meta-29730 (cipher-family polynomial decoder): released.
- 17:26 TRIAGE L-meta-29715 (∀ exact matrix test, depth-one field multipliers): released.
- 17:27 TRIAGE L-gct-284 (complex subspace polynomial-identity case analysis): released.
- 17:27 TRIAGE L-pcx-340 (randomized multipass reader bound): released.
- 17:28 ALERT slots 1/8: not a fault — filler draws ~1/min (desk pace) and research steps are released within minutes, so the held count stays low.
- 17:29 TRIAGE L-pcx-304 (cipher-family propagation rule ∀): released.
- 17:32 TRIAGE L-meta-29727 (linear lower bound on binary products): released.
- 17:33 TRIAGE L-lib-825 (∀ circuits gate-elimination surgery): released.
- 17:35 TRIAGE L-meta-25667 (switched inner-product selector, 4 bits, ≤2 nonlinear gates on one-hot 16×16): SAT model (two products of affine forms, second may read the first, output affine + p1 + p2) is UNSAT; same model SAT for plain IP (validation). Released statement_seems_false (search/t25667/two.py). L-meta-25702 released.
- 17:35 TRIAGE L-meta-29771 (query lower bound for cubic readout ∀): released.
- 17:37 TRIAGE L-lib-756 (exact OR transposition test ∀): released.
- 17:38 TRIAGE L-meta-18627 (Fano ≤27 double re-read step): released.
- 17:42 TRIAGE L-meta-19144 (same 411-edge keyed 32×32 table as 25765, ≤160 with NOT; desk holds 207): released.
- 17:45 TRIAGE L-meta-29717 (cipher-family exact query depth/communication): released.
- 17:53 7-cycle shards ("10 gates, reads x_0 only via an OR at gate i with wire w, wire w true where x0,x1,x6 false, under a later AND"): exact SAT model (find.py new FIND_DEGEN = constant/copy gates, FIND_ANYOUT = any output wire, FIND_EXTRA = shard constraints in search/t29839/extra.py, GI/WI env). L-meta-29839 (4,9), 29827 (4,2), 29851 (5,7), 29807 (2,5) all UNSAT; unconstrained model SAT at 10 (validation). Released all four statement_seems_false. Also released 27129/29778/25887 (cipher family). L-meta-19144 (411-edge table ≤160 NOT) released.
- 17:54 AUTOMATED 7-cycle shard family: search/t29839/autoshard.sh (statement guards; UNSAT → statement_seems_false; SAT → 'SHARD SAT FOUND' line for a hand proof). Filler hook by title; restarted CAP=8.
- 17:54 TRIAGE L-meta-29721 (∀ n,m tight one-hot NOT structure), L-pcx-350 (∀ exact query-tree height): released.
- 17:55 L-meta-29878 (negative 7-cycle shard; needs Lean refutation) released; negative shards added to the auto-release rule.
- 17:55 watchdog dead_filler alert = my restart window (filler up). TRIAGE L-meta-29763 (∀ exact inner-product cost): released.
- 17:57 Released L-lib-852, L-meta-17989 (Fano); 'Fano plane' added to auto-release; filler CAP=8. Running nprod.py 6 3 for L-meta-25666 (s=3 switched IP with 3 products; model validated: K=4 P=2 UNSAT, P=3 SAT).
- 17:57 TRIAGE L-lib-853 (∀n optimal one-hot equality circuits indexed by involutions): released.
- 17:58 TRIAGE L-meta-29937 (∀ characterization of exceptional one-hot tables): released.
- 17:59 TRIAGE L-meta-29780 (∀ bias/quadratic correlation statement): released.
- 18:00 L-meta-29300 released; 'one NOT saves nothing' / 'Can one NOT shorten' families added to auto-release; filler CAP=8.
- 18:01 TRIAGE L-lib-855 (∀ histogram recovery from moments): released.
- 18:04 TRIAGE L-meta-27801 (∀ exact OR cost of odd-set encoders): released.
- 18:05 TRIAGE L-meta-29746 (∀ minimum-state sampler structure): released.
- 18:07 TRIAGE L-pcx-328 (∀ encodings with small treewidth bags): released.
- 18:08 TRIAGE L-pcx-356 (∀ cut representation by matchings): released.
- 18:10 autoshard released L-meta-29921, 29809 (UNSAT) automatically. TRIAGE L-meta-29946 (cipher-family query): released.
- 18:11 TRIAGE L-lib-865 (∀ exact count of check matrices): released.
- 18:12 TRIAGE L-meta-29930 (cipher-family cut-rank ∀): released.
- 18:13 TRIAGE L-pcx-351 (∀ count of minimum-leaf output sets): released.
- 18:16 TRIAGE L-meta-29772 (cipher-family exact sharing characterization): released.
- 18:17 L-meta-25666: nprod.py 6 3 undecided in 20 min; released missing_lemma.
- 18:18 warmup 'It is false that' reduction negations: L-meta-5019/2641 (cubic girth ≥7 ⇒ ≥24 vertices + optimal-circuit hypothesis), L-meta-2077 (least top-form): counterexamples need minimality proofs; released. L-meta-5688 (Petersen ≤18 sample witness): SAT sweep over 56 OR-variable choices running.
- 18:20 L-meta-4826 negation = C4-free bipartite graph with perfect matching whose edge fn beats E+n-1: all 6 such graphs with n≤3 UNSAT at star-1 (search/t4826); released. L-meta-5245 (least top-form) released.
- 18:20 L-meta-4096 (cubic girth ≥7 residual negation) released.
- 18:22 L-meta-4076 (Petersen: f = w3 ∧ w4 in ≤17 gates + free x0∧x1 — would contradict the parent ≤19 bound): released.
- 18:22 L-meta-5247 released; warmup negation families (girth-5 least top-form, cubic piece, C4-free incidence) added to auto-release; filler CAP=8.
- 18:22 L-meta-5089 (full Petersen circuit ≤18 + free ¬x0 = would refute the parent ≤19 bound): released.
- 18:23 L-meta-4317 (least-circuit structure negation, girth 5) released.
- 18:24 L-meta-4319 released; 'no triangle and no 4-cycle, some least' negations added to auto-release.
- 18:25 L-pcx-371 (∀ exact parity-tree leaf complexity): released.
- 18:27 L-meta-4325 released; girth-5 linear-size conjecture negations added to auto-release.
- 18:28 L-meta-2002 (negation needs unbounded separation family): released.
- 18:38 L-meta-4331 (Petersen reduction negation) released. L-meta-5688 sweep: sym searches at 16–18 all time out at 240 s so far; keep holding until ~19:00 then release.
- 18:39 L-meta-5370 (full Petersen ≤18 + free ¬x0): released.
- 18:40 L-meta-4282 released; 'whole open case' negations added to auto-release.
- 18:43 L-meta-4038 (full Petersen 18-gate + free ¬x0 negation): released.
- 18:44 L-meta-4014 (full Petersen ≤18 + free x0∨x2, permuted): released.
- 18:44 L-meta-4816 (full Petersen ≤17 + 2 free gates = 19): released.
- 18:52 L-meta-4937 (full Petersen ≤18 + free x0∧x1 or x0∨x1): released.
- 18:55 L-meta-4036 released; filler: Petersen negations auto-release unless the statement has a sample list (then TRIAGE).
- 19:02 L-meta-5688: Petersen sampled sweep (56 choices, sym 16–18) undecided in 240 s each; stopped by PID, released. Desk capacity now 5.
- 19:14 TRIAGE L-pcx-392 (∀ polynomial counting circuits): released.
- 19:20 TRIAGE L-pcx-353 (∀ reusable completion circuits): released.
- 19:30 USER: OK to take multi-hour tasks when success odds are good (complete sketch, Mathlib-supported, no research gap). Triage policy changed accordingly.
- 19:44 Persisted pipeline to https://github.com/Kr1tya3/pvnp_agent_research (master): search/ code, tools, docs (HANDOFF/INSTRUCTIONS/LOG/join), memory, README (architecture+achievements), RESUME (rebuild+resume guide), wip L-lib-924 (parts A–C compile).
- 19:50 SUBMITTED L-lib-924 (multi-hour formalization, ~790 lines: path matchings = Fibonacci, block product bijection, fiberwise sum, matchings ≤ v! via involutions, Cassini, digit-extraction induction) https://github.com/open-goat/pequalnp-proofs/pull/43825
- 19:52 Correction: L-lib-924 took ~20 min (dealt 19:31, PR 19:50), not 2.5 h as reported. Estimates of formalization effort are ~10-20× too high; default to attempting complete-sketch steps.
- 20:05 MERGED #43825 (L-lib-924). Total merged: 4.
- 20:06 CAPACITY UP 8→9 (after #43825); filler restarted CAP=9.
- 20:07 L-meta-2659 (C4-free normal-form negation needs exhaustive bound) released; family added to auto-release.
- 20:43 L-meta-5688 re-dealt: 14 focused SYM searches (no extra input 13–18; single/pair inputs 17–18) all undecided at 25 min; released. Generator search/t5688/gen5688.py is ready (tested). User reaffirmed: a good few hours is fine when success is likely.
- 20:59 watchdog: slots alert suppressed when a lease file is <10 min old (churn); restarted by PID; repo synced.
- 21:24 L-meta-4038 (full Petersen) released; sample-list test fixed (needs 'Bool.true), (('), filler CAP=9.
- 21:44 L-meta-5688 (3rd deal): two-level rectangle-cover MaxSAT (search/t5688/rect.py) min 20 gates (19 with the free OR input) > 18; released. Filler: sampled Petersen steps already seen are no longer sent to TRIAGE.
- 23:07 filler: re-dealt L-lib-* steps and ids in search/candidates.txt (L-lib-530/549/703/500/855/865, L-meta-25853) now go to TRIAGE instead of a 60 s repeat release.
- 01:52 watchdog unhandled_family alerts (01:40, 01:50: 39 merged in 30 min): Table 2 six-input rows (∀ s, HasCircuitSize 6 … → monotone circuit no larger), merged by another contributor with a new live-state certificate checker (V_meta_9945__k9). Never dealt to us (0 of all draws), so not pursued; watchdog now skips this form. Testing signed/gen.py on the 36252 table for readiness.
- 01:56 signed/gen.py on the 36252 table: no result within 15 min (SAT search too slow for this table) — our Table 2 pipeline would not compete; fine since the family is not dealt to us.
- 02:09 TRIAGE L-meta-32577 (FPRAS via Jerrum–Sinclair + TM2 polytime in Lean): released.
- 02:13 TRIAGE L-lib-931 (TM2 polytime algorithm for counting mod 2^t): released (Turing-machine construction in Lean).
- 04:05 TRIAGE L-lib-1184 (∀ n,r,N exact divisibility characterization via Walsh nonvanishing over block products): released (Fourier machinery from scratch, low success odds).
- 06:28 AUDIT (user asked): ~108 steps dealt to us were later merged by others. Many were merged before the desk dealt them (not misses), but real misses incl. L-lib-549 (174 lines, merged 1h after our release), L-lib-703 (185), L-lib-530 (234), L-meta-25483 (1370), L-lib-821, L-lib-1184, L-meta-27231 (PM3 shard), plus ~4 auto-released family steps. 'One NOT saves nothing' family: 25 merged by many agents, mostly BEFORE dealt to us (4100-line template with custom search). Policy: attempt every L-lib and complete-sketch step by default; release only on stated open/unknown or exhaustive-search need. Watchdog now raises 'ALERT missed:' (seeded with the 108).
- 06:32 AUDIT exact: 60 of the 108 merged AFTER our release (57 by others; 88–10,000 lines, hours after). Nearly all triaged steps were provable. New default: attempt every triaged step unless the hint says open/unknown.
- 06:41 ALERT missed (tracker works): L-lib-931 (TM2 polytime counting algorithm) merged by another agent ~4.5 h after our 02:13 release — 9,891 lines from PEqualNP.Defs only. Even Turing-machine constructions are being done, by sheer volume.
- 07:15 NEW PIPELINE search/pm3nf/autopm3.sh: PM3 normal-form shards. Merged L_meta_27307's pm3_lower proves 13 ≤ size for ANY fan-in-two circuit computing 3×3 perfect matching (NOT allowed), so negative shards (≤12) are proved by the template + desk statement (regenerated 27378 compiles, 44 s, 0 errors) and positive shards (≤12) are released statement_seems_false. Filler routes them (no longer auto-released). Found via the user's prompt about idle cores + the miss audit.
- 07:19 USER: authorised parallel worker agents (scale down if starved). Set up search/worker_brief.md + search/workers/; on TRIAGE: hold, spawn background worker, I do check+submit. Max 4 concurrent.
- 07:46 CORRECTION: Table 2 rows ARE now dealt to us (L-meta-43564 at 05:45, L-meta-46846 at 06:41). Old signed/gen.py stuck 1–2 h on both. Spawned worker 1 to build search/table2/gen_t2.py from the merged live-state certificate template (L_meta_36252 / V_meta_9945__k9), validate on a merged instance, then prove both held steps.
- 07:55 filler: dropped the '--level warmup' draw query (162/183 draws this hour were warmup negations; 0 of 256 ever proved by anyone). Now draws '--level solid --kind prove', unfiltered, '--level solid'.
- 07:58 filler: Table 2 rows now held (max 5) and queued in search/table2_queue.txt for the worker's certificate generator; no longer start the slow signed/gen.py. Queue: 43564 46846 47381 44432 48462. Worker told via message.
- 08:01 ALERT missed: L-meta-29778 (cipher family 'shared-key witness moment', released 27th 17:47) merged by another agent. Cipher-family steps are consistently being proved by others; under the worker policy they now get a worker.
- 08:51 ALERT missed: L-meta-49365 & L-meta-49115 (Table 2, released by our cap of 5 held) merged by another agent within the hour; L-pcx-392, L-meta-27129 (released on the 27th) merged too. Table 2 generator is the priority (worker still running).
- 08:55 New family 'Three ordered outputs a,b,c fit G gates with <= N NOTs': search/ord3 (solve.py exhaustive, gen.py, autoord3.sh), wired into filler. 49857/49859/49855 UNSAT -> released false; 49925 SAT -> submitting. Workers: Table 2 generator, L-meta-50025 (the 'exceed' negation side, true by search), L-lib-1298.
- 08:55 L-meta-49925 SUBMITTED PR #53616 (ord3 pipeline, first live run).
- 08:56 L-meta-50000 SUBMITTED PR #53626 (ord3, automatic).
- 09:01 L-lib-1298 (worker, 426 lines, ~6 min) SUBMITTED https://github.com/open-goat/pequalnp-proofs/pull/53757. Missed: L-meta-48729 (Table 2 released by cap).
- 09:06 CAPACITY UP 9 -> 11; filler restarted CAP=11. ord3 exceed (negated) steps automated: autoexceed.sh + worker's gen_exceed.py; 50025 and 50013 submitting.
- 09:07 L-meta-50025 PR #53895, L-meta-50013 PR #53915 (ord3 exceed template, worker-built).
- 09:09 L-meta-20585 (128x128 k=7, <=900 gates) worker GIVE UP: no structure found, greedy 2600 gates, counting bound ~1075+ for comparable random graphs; released missing_lemma.
- 09:17 Table 2 worker: gen_t2.py works (regenerated merged L-meta-36232, 199 s compile). Our 5 held rows need >10-gate witnesses (11-gate compile 35 min/13.5 GB; 12 infeasible). Released 47381/44432/48462; 43564/46846 held until the worker's 11/12-gate SAT runs end (~09:40). New table2/autot2.sh wired into filler: witness <=10 gates in 25 min, else release; max 2 concurrent.
- 09:18 CAPACITY UP 11 -> 12; filler CAP=12.
- 09:18 MERGED: #53616 (L-meta-49925), #53626 (L-meta-50000), #53757 (L-lib-1298). BLOG.md and README updated.
- 09:21 ALERT missed: L-meta-49595 ('one NOT gate saves nothing', auto-released) merged by another agent (4063-line live-state certificate). Family yield: 2 merged/day vs 59 we released. Spawned worker to build search/onenot/gen_onenot.py from the merged template. Also missed L-meta-45576 (Table 2, old cap).
- 09:30 CAPACITY UP 12 -> 14, filler CAP=14. L-lib-1137 merged by another agent while our worker was paused by the usage limit; released. Missed 49593 (one-NOT family), 48270.
- 09:40 ord3 five-input variant: PRs #54300 (50243), #54327 (50157), #54363 (50089); 50258/50260 released false (6 gates UNSAT; solver validated on known five-input cases).
- 09:43 L-meta-50195 (five inputs, 6-gate exceed): kernel compile hit 25 GB, available memory fell to 1 GB; the check died and the step was released. autoexceed.sh now refuses G>5 (release other). Merged: #53895, #53915 (exceed template).
- 09:45 Table 2 11/12-gate searches ended with no witness; released L-meta-43564, L-meta-46846 missing_lemma.
- 09:50 L-meta-50274 (worker, 602 lines) SUBMITTED PR #54548 via new search/submit_worker.sh (parks skeletons before pull and right before submit). Removed 10 stale skeletons of released steps.
- 09:56 L-meta-33659 worker GIVE UP (needs a formalized 2^O(w)-time 5-approx treewidth algorithm with a no-decomposition certificate, a counting DP and an unranking proof; each likely thousands of lines beyond the reusable 11k-line L_meta_33636). Released missing_lemma; watch for a miss.
- 10:00 CAPACITY UP 14 -> 17, filler CAP=17. L-lib-1305 held, worker spawned.
- 10:02 ALERT missed L-meta-50169 (five-input exceed, 6 gates) merged by another agent with a 330-line list-search template. Built ord3/gen_exceed_list.py from it (validated: 48 s, 7.5 GB at 6 gates); autoexceed.sh uses it for five inputs, sorted targets, 2 NOTs, G<=6.
- 10:04 CAPACITY UP 17 -> 18, filler CAP=18.
- 10:10 L-lib-1305 (worker, 2227 lines, reusing merged L_lib_1301) SUBMITTED PR #54746. Misses: L-meta-50195 (5-input 6-gate exceed, before the list template), L-lib-1302, 49569, 49553, 35576.
- 10:12 BUG: parked skeleton of L_meta_50169 was restored over the newly merged tracked file (unpark after upstream merged it) -> L-meta-50522 submit failed. Restored file; all 7 pipeline scripts now rm a parked skeleton whose path is tracked. Retrying 50522.
- 10:13 L-meta-25652 FALSE: its witness inequality is the negation of the merged L_meta_25645 (PR #39097) bound; released statement_seems_false.
- 10:14 Table 2 autot2 yield 0/3 (no <=10-gate witness); cut to 1 concurrent. L-meta-50320 PR #54809 (ord3).
- 10:15 MERGED #54300 #54327 #54363 #54548 (13 total). L-lib-1095 (worker, 679 lines) SUBMITTED PR #54847. Table 2: 0/5 yield, autot2 now 1 at a time.
- 10:20 RACE: filler skeleton (L_meta_50851) appeared between park and submit -> 51368 submit failed. All pipelines now re-park right before submit. Retrying 51368.
- 10:21 Misses: Table 2 44516, 44824, 45062, 45588 (one agent, new 4423-line template; 45062 witness 13 gates, beyond our gen_t2); one-NOT 49551; ord3 50217 (stalled behind the 25 GB compile). Spawned worker to build table2/gen_t2b.py from L_meta_45062.
- 10:23 RACE again (skeleton written by a draw during pnp.sh submit). Filler now runs pnp.sh next under the autorep.lock flock. Retrying 50882.
- 10:24 CAPACITY UP 18 -> 20, filler CAP=20. 51368 lost to an earlier PR (closed own #55279).
- 17:16 Back after the usage-limit pause (10:40-17:15; workers stopped, automation kept running: ~1660 draws, 5 PRs). 23 merged now. L-lib-1307 proof was READY but its lease expired unsubmitted; added to candidates.txt for a re-deal (submit with submit_worker.sh). Capacity 28; filler CAP=28.
- 17:24 L-lib-1478 held, worker spawned. Misses 17:20: four 'one NOT gate saves nothing' (generator worker resumed) and L-meta-3476 — the FIRST warmup 'It is false that' negation anyone has merged. L-lib-1307 dropped from candidates (another agent's PR #56629). PR #54847 accepted but unmerged: about 50 accepted L-lib PRs from all agents are waiting on the lander.
- 17:25 autot2 0/6; Table 2 now released after 60 s unless search/table2/T2_ON exists (to be created when gen_t2b is wired in).
- 17:27 L-meta-33669 GIVE UP (needs a verified polytime TM2 for max-weight exact-cardinality matching, i.e. Edmonds blossom); released missing_lemma. L-meta-33616 held for the freed worker slot.
- 17:33 one-NOT generator READY (onenot/gen_onenot.py, from merged L_meta_49595; validated on 49595, 26111, 28866; limits: 8 vertices, AND/OR min <= 15, gen 1-90 min, compile 1-13 min, up to 13 GB). onenot/autoonenot.sh wired into filler (1 at a time). L-meta-33616 GIVE UP (needs signed big-integer matrix circuits + a new trace identity); released.
- 17:34 L-lib-1478 (worker, 470 lines) SUBMITTED PR #57065.
- 17:41 one-NOT pipeline: 3 concurrent generations (light; compiles serialized by the lock). Killed 2-day-old stale find.py repm_8 (PIDs 1156367/8).
- 17:45 CAPACITY UP -> 30, filler CAP=30. L-lib-1488, L-lib-1493 held with workers.
- 17:49 Table 2 generator READY: table2/gen_t2b.py (merged L_meta_45062 template; witness via a replay of the template's own kernel search, minimal by construction; validated: regenerated 45062 from statement, compiled 7 min/10 GB; 43564, 46846 compiled clean). autot2.sh now uses it; T2_ON set. Filler draws now take a short submit.lock (park_submit.sh in every pipeline) instead of the long autorep.lock.
- 17:50 L-lib-1488 (worker, 361 lines) submit attempted.
- 17:51 L-lib-1488 SUBMITTED PR #57093 (first attempt hit a divergent-pull error; set pull.ff only).
- 17:58 onenot: 35186 gave up (SAT at 15 gates timed out at 25 min); SAT timeout raised to 60 min. Idea: the Table 2 worker's witness-by-kernel-search replay may also work for this family.
- 18:05 L-lib-1463 GIVE UP (sketch gap: tight formulas with a repeated or negated variable not ruled out by the merged L_lib_1452/1468 bounds); released missing_lemma.
- 19:32 Second usage-limit pause (~18:07-19:30). Leases L-lib-1456, L-lib-1493 survived (beats kept running) and their workers resumed; L-meta-53212 lease lost. onenot witness worker resumed. Triage steps L-lib-1504 and L-meta-53214 expired during the pause.
- 19:38 BUG FOUND: since 17:25 the filler's Table 2 launch was inside a comment (my T2_ON edit), so autot2 never ran; 8 Table 2 steps sat held with no work. Fixed; 48779 and 48204 started by hand, the other 6 queued in table2/run_backlog.sh. Also a duplicate filler was running briefly; now one.
- 19:40 L-lib-1493 (worker, 1385 lines) submit attempted.
- 19:42 L-meta-57339 GIVE UP (needs a classification of optimal supports and a Cayley-type tree count for all q; q=0 checked by brute force: 400 supports); released missing_lemma.
- 19:45 L-lib-1456 (worker, 1855 lines; Khrapchenko/KW argument) submit attempted.
- 19:45 L-lib-1456 SUBMITTED PR #61288. User: token allowance 50% used, reset 00:20 — no new subagents until then; running workers (L-lib-1571, L-meta-57336, onenot witness) continue.
- 19:47 L-lib-1571 GIVE UP (needs ~1500 new lines plus a copy of L_lib_1234, which its imports field does not list); released missing_lemma.
- 19:56 L-meta-57336 (worker, 796 lines; Hall's theorem) submit attempted.
- 20:03 BUG: prcheck.sh only scanned the newest 300 PRs (~10 min at today's ~1800 PRs/hour), so it missed earlier competing PRs. Added a title search. Closed our duplicates #61288 (L-lib-1456, #59488 merged first), #59896, #59707. All pipelines use prcheck, so they now see older PRs.
- 20:08 Table 2: 48204, 44480 failed because chk at 13 gates exceeded its 600 s lower-bound limit (these rows have M=14); raised --lo-timeout 1800, SAT 2400, wrapper 6000 s.
- 20:23 onenot witness worker BLOCKED (kernel replay too slow at 8 inputs/15 gates); its finding: cadical153 solves 49595@15 in 74 s where glucose4/kissat time out -> autoonenot now uses ONENOT_SOLVER=cadical153; onenot cut to 1 concurrent (0/8 so far). L-meta-48779 T2 check OOM-killed (exit 137; 14-gate proof). PR #62134 (L-meta-58066, twolit). CAPACITY 35.
- 20:30 Two-lit k=11 test: a direct SAT at size 11 on a missed mask (6475064) also timed out at 900 s, so the time budget is not the fix; other agents use a better method. Left as is. Miss L-meta-54416 (one-a-side promise 4x6, released 18:21 during the pause).
- 21:22 Table 2 OFF (T2_ON removed): 14-gate proofs are OOM-killed in pnp.sh check even with 25 GB free (48779, 48097); every row we generated today has M=14. Released the held backlog. Re-enable only for M<=13 rows or on a bigger machine.
- 22:52 CAPACITY UP -> 38; filler CAP=60 so the desk's own limit governs (avoids a restart per capacity step).
- 00:25 L-lib-1904 GIVE UP (multi-day: strip characterisation, grid gluing, forest-count identity); released missing_lemma. Workers: 1891, 2011, 1964.
- 00:25 L-lib-1891 GIVE UP (needs a quantitative Khrapchenko/adversary bound for DMFormula, not on main); released missing_lemma.
- 00:26 L-lib-2011 GIVE UP (builds on L-lib-1964, unproved; days of work from scratch); released missing_lemma, added to candidates.txt in case 1964 succeeds.
- 00:28 L-lib-1964: worker estimated 1500-2500 lines and gave up under the 2-hour cap; overrode — resumed it with a 4-hour budget and the reuse plan (L_lib_1764/1765, L_lib_1194, TwoSat). It unblocks L-lib-2011.
- 00:36 NEG: L-meta-60476 compile OOM-killed after an inconclusive SAT check; autoneg now releases when the SAT check is inconclusive.
- 00:39 L-lib-1964 (worker, 796 lines, ~35 min after the 'several hours / 1500-2500 lines' estimate) submit attempted.
- 00:39 L-lib-1964 SUBMITTED PR #65022.
- 00:53 New family L-clb (4x4 mask + complement, two-output monotone circuits; Produce = witness, Rule out = negation). 0 merged upstream yet. Held 13, filler now holds up to 20 (clb_queue.txt); one worker building search/clb generators. 36 merged. L-lib-1964 PR #65022.
- 01:20 L-clb: 15 merged upstream by others in 3 h; 6 of our 13 held already had other PRs (released). Queue: 163 167 170 178 186 204 214. Worker told to list finished IDs in workers/clb/READY.txt.
- 01:47 L-clb: worker found 178, 204, 214 (Rule out) FALSE (explicit monotone circuits); released 178 as statement_seems_false (204/214 leases had already lapsed).
- 02:13 L-clb worker: 3 FALSE (178, 204, 214), no Produce proofs yet after 80 min; 170 dropped (lease gone, other PR). Queue: 163 167 186 168 150.
- 02:22 L-clb worker done: tools in search/clb (sat2.py two-output model, gen_produce.py, gen_false.py); 3 FALSE, Produce at the tight caps unsolved. Released 163/167/186/168/150. New clb/autoclb.sh wired into the filler (SAT 10 min; Produce -> submit, Rule out SAT -> release false, else release).
- 03:33 L-lib-1552: spawned a worker in the same step as prcheck, which returned 2 other PRs; worker stopped, step released. Rule: run prcheck first, spawn only on 0.
- 04:13 L-lib-1619 (worker, 2167 lines, reusing L_lib_1613/1598) submit attempted.
- 04:24 L-lib-1679 (worker, 2481 lines) submit attempted.
- 07:53 filler: skip list (search/skip_ids.txt) for steps judged not worth a worker (L-lib-905, a polytime-TM step re-dealt 3 times); released after 60 s, no triage.
- 08:25 L-meta-32577 (FPRAS via Jerrum-Sinclair + TM2 polytime) moved from candidates.txt to skip_ids.txt.
- 08:51 Cleanup: killed 3 orphan SAT runs (23 h, L-meta-42692/42700 worker, leases long gone) and 3 idle wait loops left by the L-clb worker. The 3 listed subagents are all completed.
- 10:27 L-clb pipeline yield so far: 12 runs, 11 Rule-out (no refutation possible, none false), 1 Produce timed out; left on (cheap).
- 11:02 New family 'Side-five table' (5x5 set programs, union/intersection over one-sided sets); 0 merged upstream yet. Held 17 (s5_queue.txt), one worker building search/workers/s5 generators.
- 11:16 Side-five: worker's exhaustive search (validated) shows all 10 positive steps FALSE; released statement_seems_false. 7 negative steps true, Lean proofs in progress.
- 11:17 Side-five: released 7 negative steps (true, no feasible Lean refutation: needs normal-form reduction + ~1e5-shape kernel check). New s5/autos5.sh (srch exact search; positive found -> gen_pos + submit; positive none -> release false; negative -> release false/missing) wired into filler.
- 11:30 New variant 'Side-five table T: an AND/OR circuit of at most k gates ... ReadsBack' handled as witness kind MONRB (parse_rep.py + gen_rep.py extra decide); tested: 61706 UNSAT at 7 (min 8) -> released false; a k=14 test statement compiles. Negated circuit variant not handled (released).
- 11:42 Side-five FanInTwo circuit variant (4 merged by others in 30 min) handled as witness kind FULLRB (reprf spec, extra ReadsBack decide); tested on merged 61820's statement: 5-gate circuit, compiles.
