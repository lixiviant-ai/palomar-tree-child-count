# Counting distinct trees displayed by a tree-child network

[Semple and Wicke](https://doi.org/10.1007/s00026-026-00825-x) ask whether the [counting hardness for general networks](https://doi.org/10.1137/12089394X) persists for rooted binary tree-child networks. The question also appears in the work of [Murakami and Semple](https://arxiv.org/abs/2606.14464). The accompanying paper proves #P-completeness under polynomial-time Turing reductions, even with no undirected triangles and with a leaf as each reticulation's only child.

**One query recovers the independence polynomial.** For a simple graph on m ≥ 1 vertices, give each vertex m marker positions, one for every vertex including itself. For each edge, share the two opposite positions as a single marker. Every other position gets a private alternative. A vertex's local switch affects the tree exactly when a marker arrives. The assignment of markers is visible in the tree.

For e edges, set B = 2^(m+1). If D is the distinct-tree count, then

    (-1)^m 2^e D = sum over independent I of (-B)^(m-|I|).

Modulo B+1 every summand is one. There are at most 2^m independent sets, so the least residue gives the exact count. Alternatively, read the size counts from largest to smallest by recording the nonnegative remainder modulo B and negating the Euclidean quotient at each step. For the three-vertex path the answer 836 gives the signed integer -3344. The remainders 0, 1, 3, 1 give the polynomial 1 + 3x + x².

## Reading the 13 December revision

Example 12 on page 7 follows one three-vertex path through two constructions. Without padding, 32 switchings give 14 trees. Adding private markers brings every vertex to three positions. The resulting 836 trees encode all four independent-set counts by size (Remark 11). Lemma 17 explains which coefficient counts accepting inputs, so the reduction needs one oracle call and polynomial-time postprocessing.

For the reverse direction, Lemmas 15 and 16 show how to count each tree once. Pairwise constraints describe the switchings that give the same tree. The verifier accepts only the first such switching in lexicographic order. Appendix A maps the arguments to Lean, and each entry in `formalization.yaml` gives its location in the paper.

## What is proved here

Read [Challenge.lean](Challenge.lean) in namespace `DisplayedTrees`. Start with `table_membership` and `circuit_hardness`. The former counts canonical bit strings on arbitrary finite binary tree-child networks. The latter turns a Boolean circuit with at least two wires into one restricted binary network and decodes its answer. For the independent-set argument read `bridge`, `binary_count` and `recover_from_deletions` together. At order zero the algebra counts one empty family. A nonempty source is needed for network validity.

| Paper | Compared declarations | Scope |
|---|---|---|
| §§3, 5 | `route_distinct`, `route_private`, `item_card_eq`, `route_deg`, `route_indep` | Marker construction, exact size and independent subsets |
| §3, Appendix A | `network_valid` | Finiteness, increasing layers, a root reaching every live vertex, degree constraints, fixed ordinary children, distinct input slots, private markers and reticulation profiles |
| §4 | `retained_subgraph`, `deletion_clusters`, `reach_clusters` | Deleting unused inputs and computing descendant sets by directed paths |
| §4 | `clusters_eq_iff`, `displayed_eq` | Exact equality criterion and image cardinality |
| §5.1 | `count_eq_weighted_indep`, `modular_count` | Rational weights for arbitrary option maps and the uniform modular identity |
| §5.1 | `one_query`, `path_recovery`, `shift_recovery`, `all_sizes`, `answer_bound` | Recovery from explicit clusters and directed paths, both decoders and the answer bound |
| §5, Appendix A | `recover_from_deletions` | One count after arc deletion gives the total and every size coefficient, with D at most 2^(m+m²) |
| §§2, 4, 5 | `suppression`, `reduced_recovery` | Bypassing unary chains after switching preserves all clusters and yields the same recovery theorem |
| §2, Appendix A | `display_iff`, `binary_count`, `bridge`, `query_size` | General subdivision display, compression **before** switching, validity, triangle exclusion, leaf children and quadratic vertex bound |
| §5.2 | `fibre_test`, `canonical_switchings`, `table_membership` | Binary constraints, forced flips and polynomial table verification |
| §5.3 | `source_reduction`, `source_table`, `source_edges`, `circuit_hardness`, `verifier_reduction` | One restricted query for verifier circuits, literal conflict table and decoding |
| §5.3, Appendix A | `single_blob`, `conflict_single_blob` | Deleting a third vertex cannot separate reticulations for connected sources, including circuit graphs |
| §5.1 | `regular_half`, `regular_budget`, `regular_interpolation` | Degree bound, switch budget and normalized path interpolation for positive regular degree |
| §6 | `normal_count`, `temporal_count`, `bridge_count`, `decompose` | Distinct switchings in the normal and temporal cases, bridge product and local enumeration budgets |
| §6 | `level_one` | At level at most one, count via nonadjacent parent pairs |

## Computational model

[Completeness](TreeCount/Completeness.lean) contains the combined library theorem `TreeChildCount.sharpP_complete`. Its oracle sees only the vertex mask and Boolean adjacency matrix. [Relabel](TreeCount/Relabel.lean) proves that this raw subdivision count agrees with the switching count under the address bijection. The library theorem combines the uniform upper bound with the explicit circuit reduction and charges the two rank scans as well.

[Verifier](TreeCount/Verifier.lean) gives a single depth-32 program. [Evaluation](TreeCount/Evaluation.lean) proves its Boolean interpreter correct using [Warshall](TreeCount/Warshall.lean) for reachability. [Oracle](TreeCount/Oracle.lean) proves `Machine.boolean_membership` and the reduction for any polynomially bounded family of verifier circuits with at least two wires per instance, against any oracle correct on the promised class. The bound (vertices + reticulations + 8)^97 counts indexed operations and includes both branch outcomes. Its purpose is to certify polynomial growth.

[ReductionCost](TreeCount/ReductionCost.lean) connects an n-wire circuit, n ≥ 2, to the adjacency matrix of its binary query and reads the size-n coefficient from the actual signed scan. With m = 8n, the proof bounds the intermediate address count by 8(m+1)^3, surviving vertices by 7(m+m²), and combined scan iterations by 2205(m+1)^10. This counts materialized tables and one arithmetic operation per digit step, excluding the oracle. The digit magnitudes are bounded separately. [RankTable](TreeCount/RankTable.lean) reconstructs the two enumeration rank tables from their order lists. Their additional pair scans cost at most 2(m+m²)². [Index](TreeCount/Index.lean) specifies the order by filtering the ordered pairs of the sorted vertex list and putting vertex components before items. Generic cluster identities accept any pair of finite rankings.

[CutFactor](TreeCount/CutFactor.lean) verifies both induced networks for a nonterminal bridge. [Decompose](TreeCount/Decompose.lean) derives factor and switching budgets from the vertex-deletion level criterion. [ActualLevelOne](TreeCount/ActualLevelOne.lean) computes the power of two directly on a binary tree-child network of level at most one. [Width](TreeCount/Width.lean) verifies the weighted subset recurrence for a supplied nice decomposition of the interaction graph, including a bound on table work. [WidthBits](TreeCount/WidthBits.lean) bounds the numerator and power-of-two denominator of every row.

Lean proves the results for finite tables, including binary compression, the switching verifier, one-call circuit reduction and structural counts. The library bounds table work, loop iterations, answer sizes and signed intermediate values. The connection to tape-machine definitions through uniform circuit generation and polynomial simulation, the alternative scaffold for disconnected graphs, standard block terminology, the sharper trie running time and experimental checks are manuscript arguments. These are bounds in explicit mathematical cost models. Uniformity of the family generating the input circuits is required for the usual #P interpretation. Construction of a nice decomposition and low-level runtime of Lean code are outside those bounds.

## Checking the package

Use Lean and Mathlib v4.35.0 with the included manifest. From the project root run

```sh
lake build TreeCount Solution Challenge
python scripts/check_palomar_surface.py
```

Challenge deliberately has 43 placeholder proofs. Solution imports the proof library and proves those same statements. Library and Solution treat warnings as errors. The checker compares statements, definitions and theorem order and checks the axioms of every selected theorem. To regenerate the comparison files, run `python scripts/generate_challenge.py` then `python scripts/generate_solution.py`.

## Authorship and review

The author directed the research. AI assistants developed the original argument and Lean algebra. GPT-6 in Codex developed the single-query argument, extended the formalization, checked examples and revised the manuscript. The work has undergone local mechanical checks and AI-assisted statement review. No independent human review or peer review is claimed.

The formalization is licensed under Apache-2.0.
