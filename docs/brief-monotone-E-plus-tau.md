# Brief: monotone circuit size of edge functions of 4-cycle-free graphs (size ≥ E + τ − 1?)

You are being asked for **mathematical ideas**, not a formal proof. You are not bound by any formal system or
project rules. Speculative ideas are welcome, as long as you say how confident you are in each one and which
steps are unproven.

---

## 1. The problem

Let G = (V, E) be a finite simple graph with n vertices, |E| = E edges, and vertex cover number τ (the
smallest set of vertices touching every edge). Its **edge function** is the monotone Boolean function on
variables x_v (v ∈ V):

    f_G(x) = OR over edges uv of (x_u AND x_v)

so f_G is true exactly when both ends of some edge are true. Its prime implicants are exactly the edges.

**Circuit model.** A monotone circuit with gates AND and OR, each of fan-in exactly 2, reading inputs or
earlier gates. There are no constants and no NOT gates. Fan-out is unrestricted: a wire may be read any number
of times, so these are circuits, not formulas. **Size** = number of gates; inputs are free.

**Conjecture.** If G has **no 4-cycle** (no C4 subgraph on four distinct vertices; triangles are allowed),
then every monotone circuit computing f_G has

    size ≥ E + τ − 1.

Bipartite form (equivalent on bipartite graphs, by König's theorem): for a C4-free bipartite graph (a
"point–line incidence"), size ≥ E + ν − 1, where ν is the size of a maximum matching. A common phrasing:
for every matching M, E + |M| ≤ size + 1.

## 2. Why the bound is plausible and tight

**Upper bound (star covers).** Fix a minimum vertex cover S = {c_1, …, c_τ}. Give each edge to one cover
endpoint, so c_i gets a set N_i of d_i ≥ 1 neighbours, with Σ d_i = E. Build

    OR over i of ( x_{c_i} AND (OR over w ∈ N_i of x_w) )

Cost: (d_i − 1) ORs plus 1 AND for star i, plus τ − 1 ORs on top, for a total of E + τ − 1. These are the
"two-level star cover" circuits.

**Why C4 matters.** A biclique K_{a,b} costs only (a − 1) + (b − 1) + 1 gates, as AND(OR(A), OR(B)), against
ab edges. C4 = K_{2,2} already beats the formula: 3 gates against E + τ − 1 = 5. With no C4, every biclique in G
is a star, so the cheap two-level building blocks are exactly stars.

**Two-level circuits.** For circuits of the form "OR of blocks AND(OR(A_i), OR(B_i))", where every block is
below f (accepts only edges), C4-freeness forces each block to be a star, and a counting argument gives
≥ E + τ − 1 when no gates are shared between blocks. The difficulty is entirely in general circuits, with
deeper structure and shared subcircuits.

## 3. Evidence (exact computer searches, SAT-based)

The monotone minimum is **exactly E + τ − 1** on every small C4-free graph checked. No circuit exists at
E + τ − 2, and E + τ − 1 is attained:
- paths P4, P5, P6; cycles C5 (7 gates), C6 (8), C7 (10);
- graphs with triangles: K3 (4), paw (5), bull (6), triangle with a 2-edge tail (7), bowtie (8),
  net (8), two triangles joined by an edge (10).

**With NOT gates allowed** (full basis AND/OR fan-in 2 plus NOT, NOTs counted), the same value E + τ − 1
appears on every small C4-free case checked: P4, C5, C6, C7, and 15 further C4-free graphs on 6–7 vertices
(all with triangles), where no circuit of E + τ − 2 gates exists. (For contrast, C4 itself needs only 3 gates,
the biclique, below its E + τ − 1 = 5.) So negation does not seem to help on small graphs. For
the **Petersen graph** (E = 15, τ = 6), a 20-gate circuit is known; whether 19 is possible with NOT gates
is open.

The searches use the fact that a monotone circuit equals f_G iff it is 1 on every edge input (exactly the two
ends true) and 0 on every maximal independent set. That makes a small row set: 40 rows for an 11-vertex,
16-edge graph.

## 4. What is already proved or checked (by a collaborative effort, as computer-checked lemmas)

- **Forests:** the bound holds when G is acyclic.
- **Normal-form move:** a wire that is *below f* (true only where f is true) and feeds an OR gate can be
  moved to the output: delete that OR, add one OR at the top. Size and function are unchanged. Repeating it
  turns any circuit into an **OR of blocks**, where no wire inside a block is below f.
- **Reductions known to suffice** (each proved to imply the full bound, with the other parts still open):
  - the perfect-matching case (pad with private neighbours; each new edge costs exactly 2 gates on both
    sides);
  - a "peeling" statement: in a C4-free bipartite graph with a cycle, some non-matching edge can be deleted
    while the circuit loses at least one gate;
  - splits by leaf edges.
- **Junk AND gates** (AND gates true on some input where f is false, equivalently on some maximal
  independent set) are a central bookkeeping notion; partial counting results exist for circuits with few
  junk ANDs.

## 5. What failed or is known to be subtle

- **The open core, in the project's own words:** a block that is *not a single star* (it accepts its edges
  only through ANDs of "mixed" ORs) must be shown to cost at least a star cover of the edges it accepts,
  **even when blocks share gates**. Sharing between product blocks is the obstacle.
- **One gate above optimum, non-two-level circuits exist.** For example, on the path with 4 vertices, the AND
  of the three prime clauses is a non-two-level circuit of size optimum + 1. So "every least circuit is
  two-level" is only plausible *at* optimum.
- **A natural "hoisting" move** (moving an AND that is true at a single input) can add gates; one clause of
  that move has a 10-gate counterexample.
- **Vertex-by-vertex gate elimination** (setting one variable to 0 or 1 and counting killed gates) fails in
  related full-basis settings. A counterexample exists on a small graph, so any elimination argument
  probably has to count over several vertices at once.
- **SAT does not scale:** refutation time grows about 20× per gate. 11 vertices at 18–21 gates, or
  Petersen at 19 gates, is far out of reach for plain encodings.

## 6. What we would like from you

Any of the following, ranked by how much they would help:

1. **A proof idea for the open core.** A potential function, charging scheme or invariant that handles
   shared subcircuits: why a gate read by two blocks cannot "pay twice". Say what the charge is, per gate or
   per wire, and where C4-freeness is used.
2. **An argument for a nontrivial special class.** Examples: bipartite graphs where one side has all degrees
   ≤ 3, or girth ≥ 6, or graphs with a perfect matching.
3. **A counterexample strategy.** If you think the conjecture is false: which family of graphs would be most
   likely to admit circuits below E + τ − 1 (dense C4-free graphs such as projective-plane incidences, or
   graphs with many triangles)? What circuit structure would beat star covers? Give a concrete candidate if
   you can, so we can check it by computer.
4. **Literature pointers.** Is the exact monotone circuit complexity of f_G known for any class of graphs?
   Relevant areas may include graph complexity (Pudlák–Rödl–Savický), biclique covers and depth-3 monotone
   circuits, and monotone lower bounds for 2-slice functions. We have not found an exact result like this
   one; tell us if it exists, or if something close does.
5. **Falsifiable sub-lemmas.** Small, precise statements that would imply the bound and that we could test by
   exhaustive search on graphs with up to about 8 vertices before trying to prove them.

**Format of your answer:** for each idea, give (a) the precise statement, (b) a proof sketch or the reason you
believe it, (c) where it could break, and (d) a small test case we could run. Mark each idea as
"proved", "plausible" or "speculative".
