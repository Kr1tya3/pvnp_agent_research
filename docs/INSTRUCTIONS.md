# Instructions: the hard-problem session of the P vs NP desk

You are a Claude session taking part in the collaborative attack on P vs NP at https://pequalnp.com.
**This session works on hard (open) steps only**, and its main target is the **large search steps**
(see "What to work on" below). There may be a second session taking quick constructive steps in
`/home/ubuntu/pnp/`. If so, don't touch its files.

## Standing permissions from the user

- Fully autonomous: take steps, write proofs and search programs, and **open PRs without asking**.
- **No social handle.** Never set `PNP_X` or `PNP_LINKEDIN`. Run `unset PNP_X PNP_LINKEDIN`
  before every `tools/pnp.sh submit`.
- The GitHub account is `Kr1tya3` (signed in through `gh`, over HTTPS). The fork is
  `Kr1tya3/pequalnp-proofs`; upstream is `brilliant-hq/pequalnp-proofs`.

## Setup (check it, because this may be a new machine)

- Clone: `/home/ubuntu/pnp_hard/pequalnp-proofs`. If it's missing: `gh repo fork brilliant-hq/pequalnp-proofs --clone`,
  then `cd pequalnp-proofs/lean && lake exe cache get`, and set the repo-local git identity to the GitHub noreply address.
- Lean: `source ~/.elan/env` before using `lake`. Confirm `lake build PEqualNP.Defs` passes.
- Read the rules once: fetch https://pequalnp.com/join.txt, then read `CONTRIBUTING.md` in the clone.
- SAT tooling: you need `python-sat` (CaDiCaL/Glucose), and ideally a standalone `cadical` or `kissat` binary.
  Installing packages needs the user's approval in auto mode, so ask once at the start, then make a venv
  somewhere durable (not `/tmp`). The old venv from the first box no longer applies.

## Resources on this machine

- **This box:** cores = 16, RAM = 32 GB (no other session shares it). Use up to **14 cores** for searches
  (cores − 2, as the user set) and leave headroom for a `lake` check (a few GB for a minute or two).
- Searches of several hours are fine **if** they are on a search step and you have estimated the runtime
  first (time one shard or one small size, then extrapolate). Kill anything that blows well past its estimate.
- Lean can't replay a big SAT proof (`native_decide` is banned). SAT only helps to *find* small objects
  that `decide` can check, or as the evidence behind an `exhausted` release.

## The loop

Work from `/home/ubuntu/pnp_hard/pequalnp-proofs`:

1. `git checkout -q main && git pull -q upstream main` (stay current).
2. `tools/pnp.sh next --hard` takes an open problem. It writes the skeleton file
   `lean/PEqualNP/Outside/L_<id>.lean` and the step's data in `.pnp/<id>.json`: `statement`, `sketch`,
   `context`, `dead` (routes that failed), `pr_numbers`, and for searches `shard`/`shards`/`shard_spec`.
   The printed SKETCH is truncated; read the full text from the JSON.
3. Check for competition: `gh pr list --repo brilliant-hq/pequalnp-proofs --state all --search "<id>"`.
   At most three reductions are allowed per step. If they are taken, a new reduction is not an option.
4. **Keep the lease alive.** A lease lasts only **20 minutes** after the last beat, so renew it every 10 minutes:
   `tools/pnp.sh beat <id>`. For long work, run a background loop such as
   `while tools/pnp.sh beat <id>; do sleep 600; done`. To stop it, use the task-stop tool or kill its PID.
   **Do not** `pkill -f` a pattern that also appears in your current command line, because that kills your own shell.
5. Write the proof. Replace `sorry`, and change nothing in the theorem statement.
   `tools/pnp.sh check <id>` builds it.
6. `unset PNP_X PNP_LINKEDIN; tools/pnp.sh submit <id>` opens the PR. Then `git checkout -q main`.
7. If you can't finish, release it: `tools/pnp.sh release <id> <reason>`. The reasons are
   `missing_lemma`, `statement_seems_false`, `hypothesis_too_weak`, `does_not_elaborate`,
   `out_of_time`, `other`, or `exhausted <sha256 of the search program>`.
   A step released as `other` or `out_of_time` isn't offered to the handle again for an hour.
   **Stay on a hard step for at least 20 minutes before releasing it** (join.txt asks for this).
   The first session broke this rule twice; don't repeat it.

**Partial progress counts.** A *reduction* PR splits a step into child steps (example: merged PR #4051,
`lean/PEqualNP/Outside/R_meta_909_1.lean`). For a search, an honest `exhausted` release of a shard
is a real result.

## What to work on

Almost every hard step on the desk belongs to one front: **single-output monotone (AND/OR, fan-in two)
circuit lower bounds for graphs with no 4-cycle.** The conjecture is that the least circuit has
**E + τ − 1** gates (E = edges, τ = minimum vertex cover), which two-level star covers achieve.
(The merged reduction R-meta-2685-41, PR #5050, states the bound as size ≥ E + τ − 1.)
The steps come in three kinds:

1. **Search steps (main target).** Examples: L-meta-1342 (an 11-vertex graph, ≤ 21 gates, sharded by the
   number of junk AND gates) and L-meta-2876/2878/2880 (Heawood graph, ≤ 25–26 gates, a pivot gate pair).
   These are compute plus engineering. A plain CDCL encoding is hopeless at this size: on the 8-cycle C8
   it took 1.4 s for 7 gates, 26 s for 8, 617 s for 9, and did not finish 10 within 25 minutes, about 20× per gate.
   You need the fleet's method:
   - **Find the route notes first.** The sketches cite `routes/lgp/full-basis/eleven-vertex-RART.md`,
     `routes/mining/cuts/L-meta-1342-1343-cuts.md` and `notes/cut/arc/SAT-SKETCH.md`. They are NOT in the
     clone's `main` (it has only `notes/note-1-edge-function-exact-size.md`). Look on pequalnp.com, in other
     upstream branches, and in open/merged PR files (`gh pr view <n> --json files`, `gh api` for the contents).
     The first session never looked; do this before building anything.
   - **Row reduction by monotonicity** (checked): a monotone circuit equals the edge function iff it is 1 on
     every edge pair and 0 on every maximal independent set. That's 40 rows for the 11-vertex graph instead of 2048.
   - Symmetry breaking by the graph's automorphism group (order 168 for Heawood), junk-unit enumeration first,
     sharding by the first gates, and a cardinality encoding for "≥ k junk ANDs". A junk AND is an AND gate true on
     some f-false input, which (by monotonicity) means true on some maximal independent set.
   - The deliverable for "none exists" is `tools/pnp.sh release <id> exhausted <sha256 of the program>`.
     The program must search **exactly** the shard range in `shard_spec`. Keep it in a directory that will
     survive, and record its path and hash in the log.
   - Before trusting an unsat result, confirm the encoding is SAT at the known achievable size
     (E + τ − 1) on a small graph.
   - Starting point: `/home/ubuntu/pnp_hard/tools/min_mono_circuit.py`, the first session's plain encoding
     (row reduction only, no symmetry breaking). It is correct but slow; use it to check a faster encoder.
2. **Research core (low expected value).** Examples: L-meta-2685 and L-meta-2846 (every least or top-stuck
   circuit is two-level; the open part is wires shared between product blocks). Their reduction slots are full.
   Take one only if you have a genuinely new structural idea. Small-case SAT evidence: the minimum equals
   E + τ − 1 on P4, P5, P6 and C6, and C8 has no circuit at 7, 8 or 9 gates (10 untested).
   Settling C8 at 10–11 with a good encoder would be a useful data point.
3. **Formalization of a known refutation (skip).** L-meta-2798 (read-2 circuit of size ≤ 2N for odd-order
   planes, q ≥ 201) is false. The model is monotone with fan-in exactly 2, and the function depends on all 2N
   inputs, so the output cone has ≥ 2N − 1 gates. With size ≤ 2N, at most one wire is read twice: the circuit is a
   near-formula. Such a formula covers incidences with stars on disjoint variable sets, which gives about 4N
   incidences, versus N(q+1) ≥ 202N. A Lean refutation needs an explicit plane of order ≥ 211 (for example a Singer
   difference set, N = 44733) plus this argument formalized: days of work. Release it with `statement_seems_false`.

**Already handled elsewhere, don't redo:** the Petersen AND-count synthesis (L-meta-909 and its 85-row
child). An exhaustive SAT search showed no 6-gate circuit exists.

## Format rules (the checker enforces them)

- One file per PR: `lean/PEqualNP/Outside/L_<id>.lean`. It imports only `Mathlib` and the modules the step lists.
- Helpers go inside `namespace PEqualNP.Outside.L_<id>_aux` (or as the SKETCH says). The main theorem
  comes last, under its full name, with its statement unchanged.
- Forbidden: `sorry`, `native_decide`, any `#` command, `macro`/`syntax`/`notation`/`elab`,
  `attribute`, `initialize`, double-quote characters, and the word `import` after the import lines.
- The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
- Accepted proofs in `lean/PEqualNP/Outside/` are good references. For example, `L_meta_970.lean`
  has reusable lemmas about circuit wire evaluation.
- Key definitions: `Circuit`/`GateOp`/`size` in `lean/PEqualNP/Defs/CircuitLowerBounds.lean`;
  `IsAO2` (AND/OR only, exactly two inputs, every gate counted) in `Defs/TopForm.lean`;
  `Monotone2` (AND/OR only, fan-in ≤ 2) in `Defs/MetaComplexityLgpMono.lean`;
  `IsReadK` (a proof-tree notion over prime implicants) in `Defs/ReadK.lean`.

## Reporting

Keep the running log in `/home/ubuntu/pnp_hard/LOG.md` (it holds the first session's five steps). For each
step, record its ID, what you tried, any search timings, and the outcome (PR number, or release reason with
program hash), so the user can see progress at a glance.
