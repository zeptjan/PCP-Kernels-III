# Guide for reviewers

## Read the definitions first

Every path has distinct vertices and at least one step. Hosts can have opposite arcs and several colours on one ordered pair. Parallel copies of the same colour at the same position have no effect on either path predicate. Colourings may omit colours. A finite cover list can contain repeats, so the size bounds use upper bounds. An ordinary arc-kernel tests single arcs in the base. Reachability in a coloured host is computed before restricting to candidates.

- [Model](../lean/Model.lean) fixes one arc colour through both adjacent turns. [Dynamic](../lean/Dynamic.lean) permits different witnesses on the same middle step. Compare B, {B,G}, G.
- [F1](../lean/F1.lean) uses natural numbers 0, 1, 2 for B, G, R. In the dynamic files false means blue and true green. The seven-vertex [fork](../lean/Fork.lean) uses local indices 0, 1, 2 for R, B, G.
- The paper's a, b, c, d, s correspond to Lean's a, w, v, u, s. A and B in data/ use positions 4i through 4i+3 and sink 12. H1.csv is the smaller equality example with triples and sink 9. The different 13-vertex oriented equality example appears in challenge.py.
- In deletion statements the vertices are fixed and all coloured arc subrelations are allowed. Clearing incident arcs implements vertex deletion up to restoring isolates. Any such isolate must be included and cannot affect another path.

## Where the principal claims are checked

| Paper | Lean declarations or other evidence |
|---|---|
| Theorem 1 | ByPaths.classification, ByPaths.preorderCriterion, ByPaths.repairedStatement, Dynamic.classification |
| Theorem 2 | Simulation.bijection, Simulation.problem17, Dynamic.kernelIff, Dynamic.negativeH3, Deletion.expansion |
| Proposition 3 | ByPaths.simulation, including inverse maps and the vertex cover bound |
| Lemma 4 | Fork.shape and Fork.obstruction |
| Corollary 5 | ByPaths.boundedWitness allows opposite arcs. The text combines the oriented substitutions with the fork proof. templates.py checks representatives and all 64 reflexive labelled triples. The full simultaneous bound is a written deduction. |
| Section 5 | ByPaths.unionSolution, ByPaths.compositionSolution, ByPaths.recognize_iff. The labelled count is written. |
| Section 7 | Deletion.hitA, hitW, hitV, hitU, dk_iff, compareTable and global. Response.frequencies checks the local census. |
| Theorem 6 and Lemma 7 | Deletion.damagedCriterion, exactCriterion, richardson. NoOdd excludes an even walk followed by a closing arc. A shortest odd closed walk is a cycle. |
| Corollary 8 | Deletion.critical for proper spanning arc subsets of odd-cycle lifts. The statement about isolates, the minimal-obstruction interpretation and the ordinary transfer are written consequences. |
| Section 9 | The counting arguments are written. challenge.py tests the local multiplicities, cycle recurrence and full kernel families. |
| Theorem 9 | Repair.budgetIff for every nonnegative budget. List entries naming duplicates or absent items may be discarded. Equality of minima follows in the text. |

[Theorem index](../verification/theorems.tsv) gives source lines and axiom dependencies. The ordinary and dynamic projects share F1.lean. The distinct count is 92 ordinary plus 22 additional dynamic, five local, 43 deletion, six fork and three repair declarations. Two anonymous examples and the computed three-colour list in Examples.lean are separate.

## Computational evidence

- [Ordinary](../checks/ordinary.py) tests representatives of the three-colour cases, reflexive relations up to order five and pairs of preorders through order four.
- [Dynamic](../checks/dynamic.py) regenerates B and the equality example. The driver checks these against the stored CSVs. The [challenger](../checks/challenge.py) compares complete kernel families using direct paths and the independent local equations.
- [Fork](../checks/fork.py) tests 1,024 arc masks. [Templates](../checks/templates.py) checks the joint restrictions on the ordinary examples.
- [Sweep](../checks/sweep.cpp) visits all 2,097,152 and 16,777,216 masks. The reachability routine is specialised to A and B. For each mask the search verifies a returned kernel or tests all 8,192 subsets on failure. Exactly one mask fails for each input. This is a minimality check under subgraph deletion. No claim of minimum order follows.

The paper concerns finite graphs. The local host theorem and repair budget theorem apply only to the specified lift and its subgraphs. The presence of an intact odd-cycle lift alone does not decide existence for a single damaged host. See the two masks on page 9.
