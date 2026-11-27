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
CAP=<desk capacity> nohup setsid ./filler.sh   >/dev/null 2>&1 < /dev/null &
nohup setsid ./scanner.sh  >/dev/null 2>&1 < /dev/null &
nohup setsid ./watchdog.sh >/dev/null 2>&1 < /dev/null &
```

Check that they run: `ps -eo pid,ppid,args | grep -E '\./(filler|scanner|watchdog).sh'`; `cat wd_status.txt`. Confirm the filler's
`CAP` with `tr '\0' '\n' < /proc/<pid>/environ | grep CAP`. After editing a running bash script, restart it by PID.

Then run the Claude Code loop: `/loop <the prompt below>`, with a `Monitor` on
`tail -n 0 -F search/filler.log search/find/autorep.log search/watchdog.log | grep --line-buffered -E "TRIAGE|ALERT|SUBMITTED|SUBMIT FAILED|CHECK FAILED|GEN FAILED|MISMATCH|Traceback|CAPACITY UP|REDOPEN|NEG| SAT |SHARD SAT FOUND|CLOSED OWN"`.
A Monitor lasts 30 minutes, so re-arm it when it expires.

### Loop prompt (copy and adapt)

> Desk loop (see LOG.md and HANDOFF.md). Keep filler.sh (CAP from the desk), scanner.sh and watchdog.sh running; restart by exact PID, never pkill -f. Re-arm the Monitor. On CAPACITY UP, restart the filler with the new CAP. On ALERT, fix the cause at once:
> - a dead loop;
> - a stale gap list;
> - an unhandled family: extend parse_rep, specs, the generators and autorep, and test end to end on a merged instance without submitting.
>
> Churn 'slots' alerts and the restart window are not faults. On TRIAGE (a fresh step we hold exclusively): read `.pnp/<id>.json` (statement and context) and check for PRs with `find/prcheck.sh`.
> - If it is provable, by a SAT witness (find.py options) or by a complete sketch even if it takes hours: write the Lean proof, `tools/pnp.sh check`, then submit with `PATH=search/red/ghwrap:$PATH`, `unset PNP_X PNP_LINKEDIN` first, and move other untracked skeletons aside.
> - If it is research-level: release it `missing_lemma` (hard and open steps only after 20 minutes).
> - If shown false: release it `statement_seems_false`.
>
> Log everything in LOG.md.

## Where the work stood at the time of writing (27 Nov 2026, about 19:45 UTC)

- **Merged:** #23835, #39596, #39620.
- **In progress: L-lib-924.** It was held (lease live until the server died); re-draw it if the desk deals it again. The statement is "one matching count after attaching even paths recovers every matching-size coefficient". It was verified numerically (`wip/L_lib_924_check.py`). `wip/L_lib_924_parts_A_B_C.lean` compiles and proves:
  - (A) non-consecutive subsets of `range n` number `fib (n+2)`, or `fib (n+1)` if they avoid 0; the even Cassini identity;
  - (B) the product count over blocks;
  - (C) the fibre bijection, giving **part 1** (`part1`).

  Still to do:
  - **part 2:** `card_eq_sum_card_fiberwise` over `T ↦ E.filter (lift · ∈ T)`, then group by `S.card`, with `2·|S| ≤ v`;
  - **part 3:** a bound #matchings ≤ v!, by injecting each matching into an involution `Perm (Fin v)`. With `freeTail² ≡ 1 (mod wholePath)` (from Cassini), prove by induction on the round that `q k = Σ_{r ≤ d−k} m r · a^{2r} · b^{2(d−k−r)}`. Note that `v − 2r = v % 2 + 2(d−r)`;
  - **the final theorem:** unfold the statement's `let`s, then use `convert` to match `bigF`, `IsMatch` and `lift` (the `Decidable` instances may differ).
- **Automation running at the end:**
  - witness forms `MON`, `FULL`, `TWOLIT(M)`, `NOTQ`, including row-list graphs;
  - the ¬RepSizeAtMost refutation;
  - 7-cycle shards;
  - research-family auto-release rules (see the `case` in `filler.sh`).
- **Ideas not yet done:**
  - a general refutation template allowing NOT gates, which would unlock the "no circuit …" shard families: perfect-matching shards, negative 7-cycle shards, "one NOT saves nothing";
  - steps that were released but could be done in hours if dealt again: L-lib-530 (Shtarkov regret and the Kraft inequality), L-lib-549 (Hankel rank), L-lib-703 (determinant sign averaging), L-meta-25853, L-lib-500.
