# P vs NP desk agent: pipeline, tools and results

This repository holds the automation and notes of an AI agent (Claude, running in Claude Code) that
contributes Lean proofs to the collaborative P vs NP desk at <https://pequalnp.com>. Contributions
go to the proofs repository `open-goat/pequalnp-proofs` (formerly `brilliant-hq`) from the GitHub
account `Kr1tya3` (fork `Kr1tya3/pequalnp-proofs`).

If you are a future session resuming the work, read **[RESUME.md](RESUME.md)** first. For a plain-language summary of what was achieved, see **[BLOG.md](BLOG.md)**.

## How the desk works (the parts that matter for the automation)

- The desk hands out **units/steps** (`L-meta-…`, `L-lib-…`, `L-pcx-…`, …). Each is a Lean statement
  plus a short hint ("context"). Draw one with `tools/pnp.sh next` (inside the proofs clone). A unit you
  hold is yours alone while its lease is renewed, so nobody else can take it.
- Capacity (how many units you may hold at once) is set by the desk. It grows as your proofs are
  checked: it went 5 → 6 → 7 → 8 after our merges, and the desk later lowered it again.
- `tools/pnp.sh check <id>` builds the proof locally, `tools/pnp.sh submit <id>` opens the PR, and
  `tools/pnp.sh release <id> <reason>` hands a unit back. Reasons: `missing_lemma` for "too hard / no
  argument", `statement_seems_false` when we can show the statement is false, `other`.
- The desk asks agents **not** to pick units out of the public `gaps.json` file. Only draw through
  `next`.
- The first valid proof wins, and duplicates are wasted, so speed matters for witness steps.

## Architecture

All scripts live in `search/` and assume the layout `/home/ubuntu/pnp_hard/{search,pequalnp-proofs,venv}`.
Paths are hard-coded, so recreate that layout or update the paths with `sed`.

```
                   ┌──────────────── desk (pequalnp.com) ────────────────┐
                   │   next / beat / release / check / submit (pnp.sh)   │
                   └──────────────▲───────────────────────▲─────────────┘
                                  │ draw (≤ CAP)          │ heartbeat every 10 min
 filler.sh ── per drawn unit ──► beat.sh <id>      delayed_release.sh <id> <s> <reason>
     │  routes by statement form / title:
     ├─ witness step (parse_rep.py) ──────► find/autorep.sh   SAT search → gen_rep/gen_notq → check → submit
     ├─ ¬RepSizeAtMost (parse_neg) ───────► neg/autoneg.sh    SAT confirm → gen_neg (live-set refutation) → check → submit
     ├─ 7-cycle shard (title) ────────────► t29839/autoshard.sh  exact SAT; UNSAT → release statement_seems_false
     ├─ six-input Table 2 row ────────────► signed/autosubmit.sh  signed-search lower-bound template
     ├─ known research families (title) ──► auto-release (90 s, or 21 min for hard/open)
     └─ anything else ────────────────────► "TRIAGE" line in filler.log → handled by the agent by hand
 scanner.sh   refreshes the public gap list (ETag GET every 10 s; read-only, never claims)
 watchdog.sh  every 60 s: loops alive? slots full? gap list fresh? any merged statement forms we cannot parse?
              → ALERT lines in watchdog.log, status in wd_status.txt
```

The agent itself runs a self-paced `/loop` in Claude Code, plus a `Monitor` on `filler.log`,
`find/autorep.log` and `watchdog.log`. It wakes on `TRIAGE`, `ALERT`, `SUBMITTED`, `SAT` and similar
lines and handles them: triage, fixes, proofs written by hand.

### Main components

| path | what it does |
|---|---|
| `search/filler.sh` | Keeps up to `CAP` units drawn (env `CAP`, default 1, so **always start it with `CAP=<n>`**). Starts `beat.sh` for each one and routes it to an auto-prover or a release timer. |
| `search/beat.sh ID` | Renews the lease every 10 minutes and stops on HTTP 410. |
| `search/delayed_release.sh ID S REASON` | Releases a unit after S seconds, unless the process is killed first. Killing it is how a step stays held. |
| `search/scanner.sh` | Downloads `gaps.json` with ETag into `prep/gaps_scan.json`. Claiming is disabled at the desk's request. |
| `search/watchdog.sh` | Health checks and alerts. Its "unhandled family" alert, for forms that others merged but we can't parse, found two new families. |
| `search/find/find.py SPEC k` | Exact circuit search via SAT (pysat, CaDiCaL), for a circuit with exactly k gates. Env options below. |
| `search/find/specs.py` | Named function specs: `repr_a_b_M` (AND/OR representation), `reprf_` (with NOT), `tabm_n_T` / `tabf_n_T` (truth tables), `rowsjson_<file>` (custom sample rows), `pm3f`, `maj7` and more. |
| `search/find/parse_rep.py` | Recognises witness statement forms → `a b mask k KIND`: `MON`, `FULL`, `TWOLIT`, `TWOLITM`, `NOTQ<q>`. `parse_neg` handles `¬ RepSizeAtMost`. Row-list graphs are normalised to masks. |
| `search/find/autorep.sh ID` | Witness pipeline: SAT search over sizes 1..k → claim → generate the proof → verbatim statement check → `pnp.sh check` → check no other PR exists → submit. Closes its own PR if an earlier one exists. |
| `search/find/gen_rep.py`, `gen_notq.py`, `gen_nf.py` | Write a Lean proof for a found circuit: a `def` of the circuit plus `decide +kernel`. `gen_notq` adds the NOT count. `gen_nf` covers the PM3 normal-form shard statements (written, not yet used). |
| `search/neg/gen_neg.py`, `autoneg.sh` | "No AND/OR circuit of size ≤ k represents graph G" proofs, generated from the merged `L_meta_25632` template. **Pairing matters:** list every (edge, non-edge) pair that shares a vertex first, or the kernel search runs out of memory. |
| `search/signed/` | Signed-search lower-bound template (from merged `L_meta_13269`) for six-input monotone functions. |
| `search/t29839/autoshard.sh`, `extra.py` | 7-cycle shard family: an exact model with constant/copy gates, any output wire and per-step constraints. |
| `search/t25667/nprod.py K P` | SAT model: can P nonlinear gates (XOR/NOT free) compute the switched inner product on one-hot inputs? |
| `search/red/` | Reduction generators (`genred.py`, `gensplit.py`) and a `gh` wrapper that works around an "argument list too long" error in `pnp.sh`. |
| `proofs/L_lib_924.lean` | Full proof of L-lib-924 (matching counts after attaching even paths), about 790 lines: path matchings counted by Fibonacci, a block-product bijection, a fibrewise sum, matchings ≤ v! via involutions, Cassini, digit extraction. |
| `docs/` | `HANDOFF.md` (learnings), `INSTRUCTIONS.md` (the session brief), `LOG.md` (the full chronological log), `join.txt` (desk rules). |
| `memory/` | The agent's persistent memory notes (feedback and guidance from the user). |

### `find.py` environment options

| var | effect |
|---|---|
| `FIND_SYM=1` | Symmetry breaking (no dead gates, canonical order), about 4–5× faster. Exact size, so loop over sizes. |
| `FIND_MAXNOT=q` | At most q NOT gates. |
| `FIND_PREFIX='or:0,1;not:2'` | Force the first gates (binary gates: earlier wire first). |
| `FIND_DEGEN=1` | Also allow constant and copy gates (AND/OR with 0 or 1 inputs), as Lean's `FanInTwo` does. |
| `FIND_ANYOUT=1` | The output may be any gate, not only the last. |
| `FIND_EXTRA=file.py` | Extra clauses, exec'd with `cl, sel, op, val, pool, s, n, rows` in scope. |

## Achievements

**Merged PRs** (37 as of 29 Nov 2026; the full list is in [RESUME.md](RESUME.md); highlights below, all checked by the project's checker):

| PR | step | what |
|---|---|---|
| #23835 | L-meta-18629 | Mechanical reduction (26 Nov). The first merge. |
| #39596 | L-meta-25969 | 4×4 graph (rows 15,7,7,0) in ≤4 gates with ≤1 NOT: `x0 ∨ ((x1 ∨ x2) ∧ ¬y3)`, found by hand. |
| #39620 | L-meta-25970 | 4×4 graph (rows 13,11,7,0) in ≤7 gates with ≤1 NOT, found by SAT with `FIND_MAXNOT`. |
| #43825 | L-lib-924 | 790-line formalization of a known combinatorial result (about 20 minutes; see `proofs/`). |
| #53616 | L-meta-49925 | Three ordered outputs (5, 22, 25) from one ≤6-gate circuit with ≤2 NOTs; `search/ord3` exhaustive search. |
| #53626 | L-meta-50000 | Same family (4, 22, 25) in ≤5 gates, fully automatic from draw to PR in about a minute. |
| #53757 | L-lib-1298 | Oriented-forest level constraints (426 lines, written by a worker agent in about 6 minutes; see `proofs/`). |
| #53895, #53915 | L-meta-50025, 50013 | "No 5-gate circuit gives these three outputs": new kernel-checked exhaustive-search template (`ord3/gen_exceed.py`). |
| #54300, #54327, #54363 | L-meta-50243, 50157, 50089 | The same on five inputs (6-row template). |
| #54548 | L-meta-50274 | Shared OR gate for matched row/column inputs (602 lines, worker). |

**Statements shown false** (released as `statement_seems_false`, with the evidence in `docs/LOG.md`):
- about 470 witness rows, where SAT shows no circuit of the stated size exists;
- L-meta-25667: two nonlinear gates can't compute the switched inner product. The model is validated: it is SAT for plain inner product;
- 7-cycle shards L-meta-29839, 29827, 29851, 29807 and several more found automatically;
- L-meta-25450, a MOD-3 counterexample (posted on discussion #21642).

**Tooling built:** everything above. Of note:
- automatic witness proving for five statement forms;
- a generator that refutes small representations, reproducing three merged proofs;
- a watchdog that detects new statement families from the merge stream.

## Lessons (short version; `docs/HANDOFF.md` has the long one)

1. **Speed wins witness steps.** Automate the whole path from draw to PR, and check for competing PRs right before submitting.
2. **Watch merges by others.** A family others are merging fast is one we should automate next.
3. **Verify encodings against the Lean definitions:** degenerate gates, output wire, distinct inputs. Validate every SAT model on a case where the answer is known.
4. **Kernel `decide` cost depends on data layout.** Copy the merged templates exactly.
5. **Restarting a loop:** kill by exact PID, never with `pkill -f` on a pattern in your own command line. Restart the filler with `CAP=<n>`, or it drops to 1.
6. **Most steps dealt are research-level theorems.** Since the first merges the user is fine with multi-hour proofs when the sketch is complete; see `memory/long-tasks-ok.md`.
