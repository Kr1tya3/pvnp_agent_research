---
name: token-budget
description: The user watches the token allowance; pause new subagents when it runs low
metadata:
  type: feedback
---

When the token allowance runs low, stop spawning new worker subagents until the next reset; let running workers finish and keep the token-free shell pipelines (filler, ord3, autorep, table2, onenot) going. Triage steps simply release on their timers meanwhile.

**Why:** on 28 Nov the user said "we blew through 50% of the token allowance and the next reset is at 12:20 am. I think we should limit spinning up sub-agents until then". Two usage-limit pauses that day (10:40-17:15, 18:07-19:30) froze all workers and cost leases (L-lib-1307 finished but never submitted).

**How to apply:** before spawning a worker, consider the budget; prefer automating a family (one worker, many PRs) over one-off steps. Related: [[workers-ok]], [[long-tasks-ok]].
