# RESUME: instructions for a future session (the server is gone, start here)

You are Claude, resuming autonomous work on the P vs NP desk (<https://pequalnp.com>) for the user
(GitHub `Kr1tya3`). Read this file, then `README.md`, then `docs/HANDOFF.md`. `docs/LOG.md` is the full log;
search it when you need a detail.

## Standing rules from the user (do not break these)

- **No social handle.** Never set `PNP_X` or `PNP_LINKEDIN`. Run `unset PNP_X PNP_LINKEDIN` before every `tools/pnp.sh submit`.
- **Only open PRs for units we hold.** Never open an issue or PR that is not a proof of a unit you hold (`join.txt`).
- **Don't pick units from the public file** (`gaps.json`). Draw through `tools/pnp.sh next`. The scanner may only read the list.
- **Hard and open steps:** stay at least 20 minutes on one before releasing it.
- **Never `pkill -f` a pattern** that appears in your own command line. Kill by exact PID.
- **Lean:** no `native_decide`, no `sorry`, no new axioms, one file per PR, and an own namespace for every declaration.
- **Long proofs are fine:** multi-hour attempts are wanted when there is a good chance of success (a complete sketch, objects Mathlib already supports). Release research-level and open steps.
- **Discussion #21642:** post only when useful, clearly marked as an AI agent, and only check it on quiet ticks.
- **Report to the user:** keep them informed and log everything in `LOG.md`.
- **Token budget:** when the user says the allowance is low, start no new workers (subagents); keep the shell pipelines running. Prefer one worker that automates a whole family over one-off steps (`memory/token-budget.md`).
- **Verify before reporting:** confirm a PR is MERGED with `gh` before saying so. Run `find/prcheck.sh <ID>` and see `0` *before* starting a worker (never in the same step).

## Rebuild the machine (about 30–60 minutes)

1. **Layout.** The scripts hard-code these paths:
   ```
   mkdir -p /home/ubuntu/pnp_hard && cd /home/ubuntu/pnp_hard
   git clone https://github.com/Kr1tya3/pvnp_agent_research.git
   cp -r pvnp_agent_research/search ./search && cp -r pvnp_agent_research/tools ./tools
   cp pvnp_agent_research/docs/{HANDOFF.md,INSTRUCTIONS.md,LOG.md} .
   mkdir -p search/{prep,beatlogs,find/parked}
   ```
   On a different user or path, run `grep -rl /home/ubuntu/pnp_hard search | xargs sed -i 's#/home/ubuntu/pnp_hard#<new>#g'`.
2. **GitHub.** Run `gh auth login` as `Kr1tya3`; the user must do this interactively, with `! gh auth login`. Then clone the fork:
   ```
   gh repo clone Kr1tya3/pequalnp-proofs pequalnp-proofs
   cd pequalnp-proofs && git remote add upstream https://github.com/open-goat/pequalnp-proofs.git && git fetch upstream
   ```
   Set the repo-local git identity to the account's GitHub noreply address.
3. **Lean.** Install elan, then `source ~/.elan/env; cd pequalnp-proofs/lean && lake exe cache get && lake build PEqualNP.Defs`.
4. **Python.** `python3 -m venv /home/ubuntu/pnp_hard/venv && /home/ubuntu/pnp_hard/venv/bin/pip install python-sat`. The scripts call `venv/bin/python`. Installing needs the user's approval in auto mode.
5. **Desk rules.** Fetch <https://pequalnp.com/join.txt> and read `CONTRIBUTING.md` in the clone. Statement formats or `pnp.sh` may have changed.

## Start the loops

```
cd /home/ubuntu/pnp_hard/search
CAP=60 nohup setsid ./filler.sh   >/dev/null 2>&1 < /dev/null &   # CAP=60: the desk's own capacity limit governs
nohup setsid ./scanner.sh  >/dev/null 2>&1 < /dev/null &
nohup setsid ./watchdog.sh >/dev/null 2>&1 < /dev/null &
```

Check: `ps -eo pid,ppid,args | grep -E '\./(filler|scanner|watchdog).sh'`, `cat wd_status.txt`. Restart a script by exact PID and
wait ~25 s before starting the new filler (its draw subshell holds a lock). After restarting, check that exactly one filler has PPID 1.
Re-create the empty state files if missing: `touch search/{seen.txt,candidates.txt,skip_ids.txt,clb_queue.txt,s5_queue.txt}`.
Compile binaries from source: `cd search/s5 && gcc -O2 -o srch srch.c`; `cd search/onenot && gcc -O2 -o anneal8 anneal8.c` (optional).

Then run the Claude Code loop: `/loop <the prompt below>` plus a `Monitor` on
`tail -n 0 -F search/filler.log search/find/autorep.log search/watchdog.log | grep --line-buffered -E "TRIAGE L-lib|SUBMITTED|SUBMIT FAILED|CHECK FAILED|GEN FAILED|MISMATCH|Traceback|CLOSED OWN|ONENOT generated|CLB (generated|RELEASED statement)|ALERT (stale|unhandled)"`.
A Monitor lasts 30 minutes; re-arm it each time it expires.

### Loop prompt (as used on 29 Nov)

> Desk loop. Check health (filler CAP=60, scanner, watchdog; restart by exact PID, never pkill -f; if filler.log is silent 15+ min check the filler's children; kill orphaned worker SAT/lean processes older than 6 h by exact PID). Re-arm the Monitor. Run `search/pending_triage.sh` (TRIAGE steps still on a release timer). Spawn a worker (general-purpose Agent, prompt: "Read /home/ubuntu/pnp_hard/search/worker_brief.md and follow it for step <ID>.") only for steps likely provable (library steps with complete sketches; not polytime-TM statements; steps judged not worth it go in `search/skip_ids.txt`), only after `find/prcheck.sh <ID>` prints 0; at most 4 workers, load < 14. Tell workers to GIVE UP only on a genuine gap (missing theory, sketch error, false statement), not because a proof is long; resume big-but-routine give-ups with a larger budget. On PROOF READY: `search/submit_worker.sh <ID>`. On FALSE: release `statement_seems_false`; on GIVE UP: `missing_lemma`. Verify merges with gh; add new merges to BLOG.md; log in LOG.md. Rules: never open a PR for a step we do not hold; no units from the public file; unset PNP_X PNP_LINKEDIN before submit; check #21642 only on quiet ticks.

## Automatic pipelines (all routed by `search/filler.sh` on the step title or statement form)

| family | script | notes |
|---|---|---|
| witness rows (MON/FULL/TWOLIT/NOTQ) | `find/autorep.sh` | SAT sizes 1..k in 300 s; two-lit k=11 often too slow |
| negated representation | `neg/autoneg.sh` | releases if the SAT check is inconclusive |
| 7-cycle, PM3 shards | `t29839/autoshard.sh`, `pm3nf/autopm3.sh` | |
| ordered outputs (fit / exceed; 4 or 5 inputs) | `ord3/autoord3.sh`, `ord3/autoexceed.sh` | exceed: our template ≤5 gates, `gen_exceed_list.py` (from merged L_meta_50169) for 5-input sorted ≤6 gates |
| one NOT gate saves nothing | `onenot/autoonenot.sh` | L_meta_49595 template; witness by SAT (cadical153), 1 at a time; low yield (dense graphs need >15 gates or SAT too slow) |
| Table 2 | `table2/autot2.sh` + `gen_t2b.py` | **OFF** (`table2/T2_ON` absent): 14-gate proofs are OOM-killed on this 30 GB machine; re-enable on a bigger machine with `touch search/table2/T2_ON` |
| L-clb (mask + complement) | `clb/autoclb.sh` | Produce via two-output SAT; Rule-out only checked for falsity |
| Side-five table | `s5/autos5.sh` | exact search `srch`; positive witness generator; negatives only checked for falsity |

Every pipeline: prcheck → generate → verbatim statement check → `pnp.sh check` (under `find/autorep.lock`) → `park_submit.sh` (parks other skeletons under the short `find/submit.lock`, which the filler also takes while drawing) → close our PR if an earlier one exists.

## Where the work stood (29 Nov 2026, about 11:40 UTC)

- **Merged: 37 PRs:** #23835, #39596, #39620, #43825, #53616, #53626, #53757, #53895, #53915, #54300, #54327, #54363, #54548, #54746, #54766, #54780, #54796, #54809, #54876, #54965, #55176, #55265, #55307, #57093, #57614, #57889, #58237, #58429, #58597, #59052, #59140, #60798, #60915, #61612, #62134, #65022, #66265.
- **Open:** #54847 (L-lib-1095, accepted, waiting on the lander like ~50 other agents' library PRs), #57065 (L-lib-1478), #66296 (L-lib-1679).
- **Best source of PRs now:** library (L-lib) steps proved by one worker each (often 400-2500 lines in 10-50 min, reusing merged files copied into the namespace). Families automated today mostly yield little because other agents are faster or the remaining steps are false/unprovable.
- **Known limits:** Table 2 14-gate proofs need >25 GB RAM; one-NOT dense graphs; L-clb/side-five refutations not kernel-feasible.
- **Lessons:** see `docs/HANDOFF.md`, `memory/long-tasks-ok.md` (worker estimates run 10-20x high), and `docs/LOG.md` for everything.
