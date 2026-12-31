# Paper correspondence

How this library corresponds to the paper *Query Complexity of Exact Minimum k-Cut*: which
declaration states each numbered item, where a statement differs from the text, and where a proof
takes another route.

Numbers are those of the manuscript of 30 December 2026. Lean names follow the LaTeX labels, so they
survive renumbering: `lem:cover0` is stated as `ExactKCut.Statement.cover0` and proved by the theorem
`ExactKCut.cover0`.

## Conventions

- *With high probability*: failure at most `n^{-c}` for **every** constant `c > 0`; the constants in
  the query bound may depend on `c`. The text says "a constant `c > 0`".
- *Bounded error*: error at most `1/3`.
- *Query bounds* are worst case. The type of an algorithm carries a bound `q` on every run.
- *Upper bounds* return an optimal partition and its value. *Lower bounds* are stated separately for
  each output.
- *Known degrees*: the algorithm may depend on a degree table `d` and is run on graphs with degrees
  `d`.
- `k`-partitions are ordered, as in the text. For `n < k` there are none, and `λ_k` is then `0`.

## Statements

Every numbered theorem, lemma, corollary and proposition except Lemma 16 is stated and proved: 26
results, and also the query count given after Theorem 1. Of Lemma 17, only the second sentence is
stated, with the caps after the lemma.

Files are in `ExactKCut/`. "As printed" allows for the conventions above.

| Paper | Lean | File | Differences from the text |
|---|---|---|---|
| **Theorem 1** | `min3` | `ThreeCut` | as printed |
| sentence after it, `T_sp(n) + O(n log n)` | `min3_relative` | `ThreeCut` | any algorithm finding a `1/256`-sparsifier with `Q` queries and error `ε` gives minimum 3-cut with `Q + O(n log n)` queries and error `ε` |
| **Theorem 2** | `min3_quantum` | `Quantum` | charged degrees: the algorithm knows `n` and an upper bound `m` on the number of edges, since its number of queries is fixed in advance |
| **Theorem 3** | `main_lb` | `FourOrMore` | as printed |
| Lemma 4 | `basic_identities` | `Preliminaries` | no division or subtraction |
| Definition 4 | `IsSparsifier` | `Basic` | as printed |
| Theorem 5 | `rsw_sparsifier` | `Preliminaries` | as printed |
| Lemma 6 | `certificate` | `Preliminaries` | explicit bound `r n (6 + 5⌈log₂ n⌉)` from its proof |
| Corollary 7 | `optimizer_transfer` | `Preliminaries` | as printed |
| Lemma 8 | `pair_recovery` | `Preliminaries` | says explicitly that the algorithm does not know `M` |
| Remark 9, Lemma 16 | none | | query caps are part of the type of an algorithm |
| Definitions 1, 2, 3, 5 | `atom`, `mask`, `exceptional`, `candidateFamily` | `ThreeCut` | for `k`-partitions, as Theorem 18 needs |
| Lemma 10 | `base_case` | `ThreeCut` | as printed |
| Lemma 11 | `candidates` | `ThreeCut` | as printed |
| Lemma 12 | `two_singletons` | `ThreeCut` | also returns the cost, as Algorithm 2 requires |
| Algorithm 1 | `Splits`, `Selects`, `IsSelection` | `ThreeCut` | a relation: every order of selection is allowed |
| Lemma 13 | `selection_count` | `ThreeCut` | every `k` and every threshold `q > 0` |
| Lemma 14 | `cover0` | `ThreeCut` | as printed |
| Lemma 15 | `cover1` | `ThreeCut` | as printed |
| Algorithm 2 | `evaluate`, `IsCheapest` | `ThreeCut` | the run without overflow; an overflow returns the two-singleton optimum |
| Lemma 17 | `evaluate_correct` | `ThreeCut` | second sentence only; also states that the caps `68n`, `68n`, `8705n` hold, as the text after the lemma does |
| Theorem 18 | `two_singleton_promise` | `AtMostTwoSingletons` | as printed |
| Lemma 19 | `quantum_pair_recovery` | `Quantum` | as printed |
| Theorem 20 | `quantum_dense_lb` | `Quantum` | as printed |
| Corollary 21 | `quantum_mincut_dense` | `Quantum` | as printed; the global minimum cut is `λ₂` |
| Proposition 22 | `quantum_lb` | `Quantum` | for every large `n`, with at most `n` edges |
| Remark 23 | none | | a comment on the model |
| Lemma 24 | `triangle_lb` | `FourOrMore` | as printed |
| Definition 6 | `IsLiGadget` | `FourOrMore` | as printed |
| Lemma 25 | `li_reduction` | `FourOrMore` | as printed |
| Lemma 26 | `query_preservation` | `FourOrMore` | deterministic algorithms; fix the public coins for randomized ones |
| Lemma 27 | `kge4_lb` | `FourOrMore` | as printed |
| Corollary 28 | `three_singleton_hard` | `FourOrMore` | as printed |
| Proposition 29 | `weighted_lb` | `Weighted` | explicit upper bound `n + binom(n, 2)`, for nonnegative real weights |

**Not covered.** Claims made only in passing: the lower bounds for *expected* query complexity
(proofs of Theorem 20 and Lemma 27), non-adaptivity of the upper bound in Theorem 3, weights
arbitrarily close to one (before Proposition 29), and results quoted from other papers.

## Checks on the definitions

`ExactKCut/Checks.lean` proves that the definitions behave as intended:

- the cut oracle and the cost agree with those of the CutQueryComplexity library;
- `nthDeg` is the `j`-th smallest degree, and `|W| ≤ 1`;
- `k`-partitions exist exactly when `k ≤ n`, and `λ₂` is the global minimum cut;
- Algorithm 1 always stops;
- adjacency arrays and Li's gadget exist for every graph;
- Theorem 5 and `min3_relative` imply Theorem 1.

## Proofs

Proofs are in `ExactKCut/Proofs/`. They follow the paper, except in the details listed here. "The
library" stands for the three libraries on which this one depends.

### Sections 2 and 3: cut-query algorithms

| File | Contents |
|---|---|
| `Counting`, `Partitions` | the counting that the other files share |
| `Programs` | turns query programs, whose queries are counted run by run, into decision trees |
| `Preliminaries` | Lemma 4, Corollary 7 |
| `Sparsifier` | Theorem 5 |
| `Certificate` | Lemmas 6 and 10 |
| `Recovery` | Lemma 8 |
| `Candidates` | the bound of Lemma 10, named `base_case_bound`, and Lemma 11 |
| `TwoSingletons` | Lemma 12 |
| `Selection` | Lemma 13 |
| `Cover` | Lemmas 14 and 15 |
| `Evaluate` | Lemma 17, as stated |
| `MinThreeCut` | Theorem 1, and the query count after it |
| `TwoSingletonPromise` | Theorem 18 |

The following are proved for every `k`, and Theorem 18 uses them:

- a minimum `k`-cut of `G` is a candidate, at any accuracy `0 ≤ γ < 1`
  (`IsSparsifier.mem_candidateFamily`);
- a candidate costs at most `((1+γ)/(1-γ))² λ_k(G)` (`IsSparsifier.cost_le`). The additive bound of
  Lemma 11 is proved only as stated, for `k = 3`; it fails for general `k` and `γ`;
- `λ_{k+1}(G) ≤ ∑_{v ∈ S} d(v)` for `k` vertices `S`, if `n > k` (`minKCut_le_sum_deg`);
- the covering argument, for constants that satisfy an explicit inequality
  (`mem_or_exists_of_separatedLarge`).

Differences from the paper:

- **Theorem 5.** The paper quotes it from Rubinstein, Schramm and Weinberg. Here it follows from the
  library's theorem for weighted graphs, which is after Plevrakis, Ragavan and Weinberg.
- **Lemma 6.** The library finds the spanning forests, by merging components. The paper grows one
  component at a time.
- **Lemma 10, second part.** The certificate always has `r = 3`, instead of `r = d₁ + D + 1`.
- **Theorems 1 and 18.** The sparsifier is found first, even in the case of small degrees, where it is
  not needed. One cap on all later queries replaces the caps on each recovery (Remark 9). If the
  sparsifier failed and the cap is reached, the output is a fixed one, instead of the two-singleton
  optimum (Lemma 16).
- **Theorem 18.** For small degrees the certificate has `r = 2k²` instead of `1 + d₁ + ⋯ + d_{k-1}`. The
  candidates with zero, one and two singleton parts are evaluated together: the search for an edge
  between two isolated vertices covers all candidates of least base value. This search runs a binary
  search at every vertex and makes `O(n log n)` queries; the paper tests every vertex, then runs one
  binary search, and makes `O(n + log n)`. The bound of the theorem covers both.

### Section 4: quantum algorithms

`QuantumPrograms` has the rules for composing quantum algorithms, `QuantumRecovery` Lemma 19 and the
search for one edge, `QuantumSparsifier` the sparsifier with its number of queries, and
`QuantumMinThreeCut` Theorem 2. Theorems 1 and 2 share the correctness proof of Algorithm 2
(`cheapest_correct`) and the last step of Lemma 12 (`exists_best_of_search`).

- **Lemma 19.** The paper quotes the sparse-string algorithm of Apers and Lee and looks up the edges it
  finds with further neighbour queries. Here it is the library's version of that theorem, which gets
  the quantum algorithm from a classical scan of the positions, through the adversary bound. Its output
  contains the entries of the arrays, so no further queries are needed.
- **Sparsifier.** The paper quotes the algorithm of Apers and de Wolf. Here it is the library's theorem.
  In each round that algorithm keeps a packing of spanning forests, and goes on with a random half of
  the other edges at twice the weight. With it, the bounds of Theorem 2 have the factor `log⁶ n`.
- **Lemma 12.** The paper uses quantum search for an edge `uv` with `d(u) + d(v) = d₁ + D`. This is the
  least degree sum over all pairs of distinct vertices, so there may be no such edge, and then the
  search reports that. Here a classical scan that stops at the first such edge becomes a quantum
  algorithm as in Lemma 19.
- **`D ≤ 1`.** For `D = 0` the paper isolates two vertices of degree zero, and for `D = 1` it finds the
  components with the quantum connectivity algorithm. Here the sparsifier is found for every `D`. A
  candidate costs at most `(1 + 1024/65025) λ₃(G)`. For `D ≤ 1` this is less than `λ₃(G) + 1`, because
  `λ₃(G) ≤ 2D`, so every candidate is a minimum 3-cut.
- **Caps and value.** All recoveries have the cap `8705n`, instead of `68n`, `68n`, `8705n` and
  `2(n-1)`. The value is the number of crossing edges recovered at the end, instead of the cost that
  Algorithm 2 computed.
- **Overflow.** If a recovery reports more edges than its cap, Algorithm 2 returns the two-singleton
  optimum. Here the recovered set counts as empty and the algorithm goes on, so the outputs can differ.
  This matters only after an error: if the sparsifier and all steps so far are correct, no set exceeds
  the cap, and there is no overflow.
- **Errors.** Each step errs with probability at most `n^{-(c+2)}` instead of `n^{-2}`, because the
  theorem is proved for every `c`.
- **Charged degrees.** Reading the degrees takes `n` queries, as in the paper. After that, two queries
  simulate each query of the algorithm for supplied degrees, because the two oracles answer in
  different types.

### Section 4: quantum lower bounds

`QuantumAdversary` has the lower bounds for Hamming weight and for parity, `Switching` the graphs with
switched edges and their adjacency arrays, `QuantumDense` Theorem 20 and Corollary 21, and
`QuantumSparse` Proposition 22.

- **Hamming weight `k - 1` or `k`.** The paper quotes the lower bound from Nayak and Wu. Here it is
  proved from the library's adversary bound, by comparing strings that differ in one bit.
- **Simulation of queries.** In the paper, `O(1)` queries to the string `x` simulate a query to the
  graph. Here each entry of the arrays depends on at most one bit of `x`, and the adversary bound is
  applied to the arrays directly.
- **Theorem 20.** The graphs `H_x` and `G_x` are the same. The paper bounds the cost of a 3-partition of
  `G_x` by cases, according to the numbers of parts that meet `H_x` and the clique `J`. Here there are
  two cases: two parts that meet `H_x`, or two that meet `J`. A set of crossing edges tells the two
  weights apart by whether it has an edge of `J`, instead of an edge of `H_x`. The family `𝒳` in the
  statement is the set of all connected graphs with the degrees `d`, with every order of their arrays;
  it contains the graphs `G_x` with `|x|` equal to `k` or `k - 1`.
- **Proposition 22.** The paper quotes the lower bound for connectivity with supplied degrees from Dürr,
  Heiligman, Høyer and Mhalla, and adds an isolated vertex. Here the reduction starts from the parity of
  `p` bits, for which the same adversary bound gives `Ω(p)`. The bits switch edges between two copies of
  a cycle with `p` vertices, and the result is two cycles or one. One or two more vertices form a further
  component, so that there is a graph for every `n ≥ 7`.

### Section 5: fixed `k ≥ 4`

`LiGadget` has Lemma 25, `Communication` turns cut-query algorithms into protocols, `Triangle` has
Lemma 24 and `QueryPreservation` Lemma 26. `LowerBound` has the argument that Lemma 27 and Corollary 28
share, and `Reconstruction` the upper bound of Theorem 3 and Corollary 28. `FourOrMore` has Lemma 27 and
Theorem 3, and `ThreeSingletons` Corollary 28.

- **Set disjointness.** The paper quotes the lower bound from Razborov. Here it is the library's
  theorem, proved by the information-complexity argument of Bar-Yossef, Jayram, Kumar and Sivakumar.
- **Randomized algorithms.** In the paper the players simulate the randomized algorithm with public
  coins. Here they simulate deterministic algorithms: for every distribution on the inputs, one with the
  same number of queries errs with probability at most `1/3`. The library's minimax theorem then gives a
  public-coin protocol.
- **Theorem 3 and Corollary 28, upper bounds.** The paper reconstructs the graph with the additive
  queries of Grebinski and Kucherov. Here it is reconstructed by the library's algorithm for directed
  graphs with unit capacities.
- **Lemma 27 and Corollary 28, sizes.** The clique of Li's gadget absorbs the vertices left over by
  rounding, so no extra isolated base vertices are needed for padding. The values of `p` and `t` differ
  accordingly.
- **Corollary 28.** The paper attaches the `k - 4` pendant cliques at once, to one vertex of the gadget's
  clique, and counts the parts that meet the gadget. Here they are attached one at a time, each to an
  arbitrary vertex of the graph built so far, and `k` grows by one in each step.

### Section 6: weighted graphs

`Weighted` has Proposition 29.

- **Proposition 29.** The paper bounds the entries of an integer solution `z` in terms of `n`, by
  Gaussian elimination or Cramer's rule. Here Mathlib's form of Siegel's lemma gives one solution for
  every nonempty set of fewer than `binom(n, 2)` cuts, and `K` exceeds the entries of these finitely
  many solutions. The set used in the proof contains all cuts around single vertices.

## Credit for Corollary 21

Corollary 21 is a known result. It is due to Apers and Lee
([arXiv:2011.09823v4](https://arxiv.org/abs/2011.09823v4), Theorem 29) and, independently, to Lu, Ren,
Liu and Tang ([arXiv:2611.17845v2](https://arxiv.org/abs/2611.17845v2), Theorem 1.2) and Senge
([arXiv:2612.01141](https://arxiv.org/abs/2612.01141), Section 10.33.10). The proof of Theorem 20 uses
the edge switches of Apers and Lee.
