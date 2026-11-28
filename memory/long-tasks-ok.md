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

**Audit (28 Nov):** about 108 steps the desk dealt us were later merged by others. Real misses were steps I called research-level: L-lib-549 (174 lines, merged 1 h after our release), L-lib-703 (185 lines), L-lib-530 (234 lines), and L-meta-25483, L-lib-821, L-lib-1184 and L-meta-27231 at 1–3k lines. Default to ATTEMPTING library steps and any step with a complete sketch; "general theorem" is not a reason to release. The watchdog now raises `ALERT missed:` when that happens.

**How to apply:** at TRIAGE, judge feasibility, not length. Hold the step (kill its delayed release; beat keeps the lease) and work it to a `tools/pnp.sh check` pass. Still release genuinely open or research-level steps, and anything whose sketch has a gap. Related: [[pnp-desk-loop]].
