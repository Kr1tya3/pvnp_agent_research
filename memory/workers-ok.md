---
name: workers-ok
description: User authorised parallel worker agents for proofs (28 Nov); scale down if CPU or memory is starved
metadata:
  type: feedback
---
The user authorised running parallel worker agents on desk steps: "manage the workers as you see fit, we paid for the compute so we might as well use it. If processes start to get cpu starved, you can scale them back down".

**Why:** proof writing in the main session was the throughput bottleneck while the cores sat idle, and the 28 Nov audit showed that most triaged steps are provable within hours.

**How to apply:**
- On TRIAGE, hold the step: kill its delayed_release, and the beat keeps the lease.
- Spawn a background Agent with `search/worker_brief.md` plus the step ID. It works in `search/workers/<ID>/`, compiles with `lake env lean`, and never touches git or the desk.
- On PROOF READY: copy the file to `lean/PEqualNP/Outside/`, run `tools/pnp.sh check`, prcheck, then submit as usual (under the `autorep.lock` flock).
- Run up to 4 workers, at about 4 GB each out of 30 GB. Watch `uptime` and `free`, and scale down if load stays above 14 or available memory drops below 6 GB.

Related: [[long-tasks-ok]].
