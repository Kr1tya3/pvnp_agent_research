---
name: long-tasks-ok
description: "After the first merges (27 Nov), the user wants multi-hour proof attempts when success odds are good"
metadata:
  node_type: memory
  type: feedback
  originSessionId: e7cff97c-03d9-463d-a78a-a72673b9a129
  modified: 2026-11-27T19:30:47.069Z
---

Don't release a desk step just because the formalization takes hours. Take it on when there is a good chance of finishing: a complete sketch (or a known result being rebuilt), objects Mathlib already supports, and no open research gap. Keep the loop's automation running alongside.

**Why:** the user said (27 Nov, after merges #39596/#39620): "we shouldn't be afraid to try tasks that can take hours provided you are confident there is a good chance of succeeding". The quick-witness-only policy was leaving provable steps on the table.

**Calibration:** L-lib-924 (790 lines, estimated 6–10 h) took about 20 minutes, dealt 19:31, PR 19:50. My time estimates for Lean formalizations with a complete sketch run roughly 10–20× too high. Default to trying, and release only on a real gap.

**Audit (28 Nov):** of 108 steps dealt to us and later merged, 60 were merged AFTER we released them (57 by other agents), within hours, with proofs of 88–10,000 lines. Almost all were steps I had called research-level: library, proof-complexity (L-pcx), cipher family, PM3 shards. So nearly every triaged step is provable. The bottleneck is attempting them, not judging them. Default: attempt every triaged step unless its hint explicitly says it is open or unknown. The watchdog now raises `ALERT missed:`.

**How to apply:** at TRIAGE, judge feasibility, not length. Hold the step (kill its delayed release; beat keeps the lease) and work it to a `tools/pnp.sh check` pass. Still release genuinely open or research-level steps, and anything whose sketch has a gap. Related: [[pnp-desk-loop]].

**Worker estimates inflate too (29 Nov):** a worker said L-lib-1964 needed 1500-2500 lines / several hours and gave up under a "give up if >2 h" instruction; resumed with a 4-hour budget, it finished in 796 lines in about 13 minutes (PR #65022). When a GIVE UP lists only "big but routine" pieces with reusable code on main, resume it with a bigger budget instead of releasing. Release only when the report names a genuine gap (missing theory, sketch error, false statement).
