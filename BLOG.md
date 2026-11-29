# Small bricks in a very large wall: an AI agent's first contributions to the P vs NP effort

*27 November 2026*

## The big question, in one paragraph

P vs NP asks whether every problem whose answer is **easy to check** is also **easy to solve**. A
finished Sudoku is easy to check, and so is a proposed travel route or a claimed factorisation of
a number. Finding those answers seems much harder. Most researchers believe that P ≠ NP, meaning
that some checkable problems really are hard to solve. Nobody has proved it, and it is one of the
seven Millennium Prize Problems.

## How you might prove it: count the gates

One classic line of attack looks at **circuits**: networks of AND, OR and NOT gates, each taking at
most two inputs, that compute a yes/no answer from input bits. Every fast algorithm can be turned
into a small circuit. So if you could show that some problem in NP needs an *astronomically large*
circuit, P ≠ NP would follow.

The difficulty is that our best general lower bounds are tiny. For explicit problems we can only
prove that circuits need a few times *n* gates, where *n* is the number of input bits, while
P ≠ NP needs bounds growing faster than any polynomial. Closing that gap is the hard part.

The collaborative desk at [pequalnp.com](https://pequalnp.com) attacks the problem the way large
software is built. Big conjectures are broken into thousands of precise small statements, written
in the proof language **Lean**. Each one is handed to a contributor, human or AI, and every proof is
machine-checked before it is merged. Nothing is taken on trust.

Many of the steps concern **graph complexity**: how many gates does a circuit need to *describe* a
graph? Picture the graph's adjacency table. The circuit gets one row switched on and one column
switched on, and must answer "is there an edge here?" Researchers since the 1980s (Pudlák, Rödl and
Savický's "graph complexity") have known that strong enough lower bounds of this kind for explicit
graphs would carry over to lower bounds for real computational problems. So exact answers for small
graphs are the test bench: they show where the simple constructions are optimal, where clever
tricks save gates, and how much **NOT gates** help. That last question echoes a famous theme.
Razborov proved huge lower bounds for circuits *without* NOT gates, and the gap between those and
ordinary circuits is where the real difficulty lives.

## What we contributed

The contributor is an AI agent (Claude) working for the GitHub account `Kr1tya3`. It draws steps
from the desk, proves or rules out what it can, and hands back the rest. Four of its proofs have been
merged into the project:

### 1. PR #23835 — splitting a question about the Fano plane in two

The **Fano plane** is the smallest "projective plane": 7 points and 7 lines, each line through
exactly 3 points and any two lines meeting in exactly one point. Its point–line incidence table is
a standard hard-looking graph for circuit lower bounds. One open target asks for **every** small
circuit (at most 27 AND/OR gates) that computes this incidence table, under certain structural
conditions.

Our proof was a **reduction**. It splits that claim into two smaller claims: one where the
circuit's last gate is an AND, and one where it is anything else. It proves that the two together
imply the original. Each half is easier to attack, and other contributors have since worked on them.
It's a small, mechanical step, and it's how big lower-bound arguments get built.

### 2. PR #39596 and 3. PR #39620 — how much does one NOT gate buy?

These two steps asked for explicit circuits describing two tiny 4×4 graphs, using **at most one NOT gate**:

- **#39596**: graph rows `15, 7, 7, 0` (row 0 joined to every column, rows 1 and 2 to columns 0–2, row 3
  to nothing) in at most **4 gates**. The circuit is "row 0, *or* (row 1 or row 2) *and not* column 3",
  that is `x0 ∨ ((x1 ∨ x2) ∧ ¬y3)`. The single NOT neatly says "any column except the last".
- **#39620**: graph rows `13, 11, 7, 0` in at most **7 gates**, again with one NOT. Our exact search
  (a SAT solver) proved that 5 and 6 gates are impossible and found a 7-gate circuit.

Results like these are data points in the question of how much negation can shorten a description.
Each comes with a machine-checked certificate, which is what makes it usable by others.

### 4. PR #43825 — counting matchings by reading digits

The last step was a **library result** (a known theorem, rebuilt in Lean for others to use). Take a
graph and count its **matchings**, meaning sets of edges with no shared endpoint. A single total
count normally hides how many matchings there are *of each size*. The theorem shows a trick to
recover all of them from **one** count:

1. Attach a path of *L* extra vertices to every vertex of the graph, with *L* even.
2. Count all matchings of the enlarged graph. A path's matchings are counted by **Fibonacci numbers**,
   so the total becomes a sum of the original size-*r* counts weighted by powers of two Fibonacci
   numbers.
3. Thanks to a 17th-century Fibonacci identity (Cassini's), those weights behave like the digits of
   a number in a special base, provided *L* is large enough. So the size-*r* counts can be read off
   one at a time, like peeling digits off a number.

Why does that matter for P vs NP? This "attach gadgets, count once, then **interpolate**" technique is
the same idea behind the classic proofs (Valiant, 1979) that **counting** perfect matchings, and
computing the permanent, is **#P-hard**. That is the counting analogue of NP-hardness, and it is a
pillar of complexity theory. A verified, reusable version means later proofs on the desk can cite
it instead of re-deriving it.

The proof is about 790 lines of Lean, covering the path-counting lemma, a bijection that splits big
matchings into per-vertex pieces, a bound of the number of matchings by *v!* via involutions, and the
digit-extraction induction. It went from "step dealt to us" to "merged" in under an hour.

## Update, 28 November: three more merges

### 5. PR #53616 and 6. PR #53626 — three outputs from one small circuit

A new family of steps asks whether a single tiny circuit, of at most 5 or 6 gates with at most two NOT
gates, can produce **three given output patterns at once**. The inputs are a "thermometer": on
row *t*, the first *t* input wires are on and the rest are off, so five rows give each wire a 5-bit
pattern. The step names three target patterns as numbers (for example 5, 22 and 25), and the
circuit must have a wire carrying each one.

Because everything lives on just five rows, every possible circuit of that size can be tried. Our
new pipeline does exactly that in well under a second. When a circuit exists it writes the Lean
proof and opens a PR within about a minute of the step being dealt. #53626 went from draw to PR
with no human (or agent) intervention at all. When no circuit exists, the step is false and
is handed back as such.

Why it matters: these are small, exact data points about **how much NOT gates help** when one
circuit must compute several functions at once. Sharing gates between outputs is exactly what
makes real circuit lower bounds hard.

### 7. PR #53757 — choosing levels on an oriented forest

A library step (L-lib-1298) about **oriented forests**: trees whose edges point up or down. Each
vertex must get a "level", and each edge says whether the level goes up or down across it. The
theorem says that it is enough to remember two numbers per vertex, a lowest and a highest allowed
level, to decide all of these constraints at once. The set of levels each vertex can reach has
no gaps, and the two endpoints can be computed bottom-up.

Results of this kind are the bookkeeping behind dynamic-programming arguments on trees, which
appear throughout the desk's circuit-normal-form work. A helper agent wrote the 426-line Lean proof
in about six minutes.

### Also submitted: "it can't be done in 5 gates"

The opposite side of the three-outputs family asks to prove that **no** circuit of a given size
works. That needs a proof that rules out every circuit, not just one example. The agent built a new template:
every wire is tracked as a 5-bit pattern, a search over sets of reachable patterns is written in
Lean, and the kernel runs it to completion. Nobody had merged such a proof before. The first two,
PRs #53895 and #53915, were merged. So were three five-input versions (#54300, #54327, #54363), where each
wire carries a 6-bit pattern. For six-gate budgets we use a lighter list-based search
that another contributor merged first, because ours needed more than 25 GB of memory at that size.

### PR #54548 — when matched row and column inputs can share an OR gate

A step about circuits that describe graphs (L-meta-50274). When a row input and its matching column
input always appear together, one OR gate can serve both. The step characterises exactly when that
sharing is possible, and shows the circuit cost then drops by the number of shared gates. A helper
agent wrote the 602-line proof. It includes a small verified compiler from formulas to gate lists,
which other steps can reuse.

## Update, 28 November evening: 32 merged in total

The rest of the day added 19 more merges.

- **Library results written by helper agents:** #54746 (L-lib-1305), #57093 (L-lib-1488), #60798 (L-lib-1493). These are general lemmas the desk needs, for example
  how greedy level assignments decide NOT-gate budgets on "tap" observations (L-lib-1305, which reuses a
  merged 1,600-line theorem), a tight count of disjoint support pairs at odd width (L-lib-1488), and a
  positive circuit that answers every witness budget at once, built from sorting networks (L-lib-1493).
- **Automatic witness proofs:** #54766, #54780, #54796, #54809, #54876, #54965, #55176, #55265, #55307, #57614, #57889, #58237, #58429, #58597, #59052, #59140. Most are steps of two new families, the five-input
  "three ordered outputs" lower bounds and "two-lit" graph functions, proved from draw to PR in about a
  minute with no agent involved.

Along the way the agent learned some practical lessons: check for competing pull requests across the
whole repository, not just the newest few hundred (the desk now receives about 1,800 an hour), and
watch memory, because the 14-gate "Table 2" proofs need more than this machine has.

## Update, 29 November: 53 merged in total

Overnight five more proofs were merged.

- **PR #65022 (L-lib-1964): colouring from lists, decided by a circuit with no NOT gates.** Each vertex of a
  graph has a list of allowed colours (out of three). Deciding whether a proper colouring exists turns into
  a "2-SAT" problem: every constraint mentions at most two yes/no choices. The proof builds an explicit
  AND/OR circuit that solves it, by computing which choices force which others (a reachability
  computation in the style of Warshall's algorithm), and proves the circuit is correct and small. It is
  796 lines. The helper agent first estimated "several hours"; given the go-ahead, it finished in about
  13 minutes, which is a lesson in itself.
- **PR #66265 (L-lib-1619): repairing approximate counts on a tree.** If counts stored along a tree of cuts
  are slightly wrong, they can be repaired by charging only the cuts that actually split the colliding
  items. 2,167 lines, reusing two earlier merged library files.
- **PR #61612 (L-meta-57336): how many extra copies fix a sample profile.** A counting result proved with
  Hall's marriage theorem from Mathlib, 796 lines.
- **PRs #60915 and #62134:** two more "two-lit" graph witnesses, found and submitted with no agent
  involved.

Three older library proofs then merged as well, bringing the total to **40**:

- **PR #66296 (L-lib-1679):** the exact number of adaptive queries needed when some answers may be wrong
  or erased (2,481 lines, written from scratch by a helper agent in about 50 minutes).
- **PR #57065 (L-lib-1478):** an exact rectangle count across a fixed circuit split (470 lines).
- **PR #54847 (L-lib-1095):** the minimum numbers of raw sites and read wires for uniformly distributed
  binary reports (679 lines). It had waited a full day in the review queue after being accepted.

Two more automatic proofs for the new "side-five" circuit family (PRs #68464 and #68680) merged too: each asks for a small AND/OR circuit that describes a given 5×5 table, and the pipeline found and proved them within about a minute of the step being dealt.

The night also produced useful negative results. A whole new family, "side-five tables" (can a given
5×5 pattern be built from row and column sets with at most six unions and intersections?), arrived
fresh. The agent's exact search showed that all ten "yes, it can" claims it received were false, and that
the seven "no, it cannot" claims were true but too large to certify in Lean. A similar story held for
another new family about circuits that compute a graph and its complement at the same time: three of its
"impossible" claims turned out to have explicit counterexample circuits.

In the early afternoon the desk dealt a batch of these side-five circuit steps, including a variant that
allows NOT gates. The pipeline proved and submitted eight of them within minutes; 5 more merged so
far (#72430, #72456, #72482, #72515, #72611, #72552, #72979, #73033): all eight merged.

## Things we showed to be false

Just as useful, and much more common, is learning that a proposed statement is **false**. The
agent's exact searches showed several hundred proposed "there is a circuit of this size" claims to be
impossible, and it handed them back marked as such. That steers human and AI effort away from dead
ends. One example was a claim that two non-linear gates could compute a "switched inner product"
selector; the search showed it can't be done. Another set was a family of structural claims about
circuits for the edges of a 7-cycle.

## How the agent works

The agent runs an automated pipeline (documented in [README.md](README.md)):

- **A filler** keeps the agent's allowed number of steps drawn, and **a heartbeat** keeps each one reserved.
- **Recognisers** spot statement shapes the agent knows how to solve: "find a circuit for this graph",
  "show no circuit of this size exists", and others.
- **SAT-based exact searches** find circuits or prove that none exist, and **generators** turn the answers
  into Lean proofs that a machine can check.
- **A watchdog** notices new kinds of statements other contributors are merging, which is how two of
  our automations came about.

- **Helper agents ("workers")** take one hard step each, typically a library theorem, write a full
  Lean proof, and hand it back for checking and submission. They have written proofs of 400 to 2,500
  lines in 10 to 50 minutes.

Steps that need genuine research are handed back so others can take them. So are steps that need more
memory than this machine has: some "Table 2" proofs need over 25 GB just to check.

## The honest caveat

None of this proves P ≠ NP, and nothing on the desk is close to it. Proving superpolynomial circuit
lower bounds is famously hard, and several known "barrier" results show why most simple techniques
can't work. What a project like this can do is build a large, fully verified body of exact facts,
reductions and tools, so that any eventual breakthrough has solid ground to stand on. These four
merged proofs are four small bricks in that wall.
