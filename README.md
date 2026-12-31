# ExactKCut: the query complexity of exact minimum k-cut in Lean

[![CI](https://github.com/troyjlee/exact-k-cut/actions/workflows/ci.yml/badge.svg)](https://github.com/troyjlee/exact-k-cut/actions/workflows/ci.yml)

A Lean 4 and Mathlib formalization of the paper *Query Complexity of Exact Minimum k-Cut*. A minimum
`k`-cut of a graph is a partition of its vertices into `k` nonempty parts with as few edges as
possible between different parts. The paper asks how many queries an algorithm needs to find one
exactly, in two models:

- **Cut queries.** A query is a set of vertices, and the answer is the number of edges that leave it.
- **Adjacency arrays.** A query asks for the `i`-th neighbour of a vertex. The algorithms are quantum.

Every numbered theorem, lemma, corollary and proposition of the paper is stated and proved, except
Lemma 16 and the first sentence of Lemma 17. Those two say that the algorithm stops within its query
caps and always returns a partition, which the type of an algorithm ensures here. The
[paper correspondence](docs/PAPER_CORRESPONDENCE.md) maps each result to its Lean statement, and
records where a statement or a proof differs from the paper.

## Main results

All names are in the `ExactKCut` namespace. The theorem `min3` proves the proposition
`Statement.min3`, and so on, so the statements can be read without the proofs. Graphs are simple, with
`n` vertices and `m` edges, and `Õ` hides powers of `log n`.

- **Minimum 3-cut** (Theorem 1, `min3`). A randomized algorithm finds a minimum 3-cut and its value
  with `Õ(n)` cut queries. It fails with probability at most `n^(-c)`, for any constant `c`.
- **Few singleton parts** (Theorem 18, `two_singleton_promise`). The same holds for every fixed
  `k ≥ 3`, on graphs with a minimum `k`-cut in which at most two parts are single vertices.
- **Fixed `k ≥ 4`** (Theorem 3, `main_lb`). In general, deterministic and randomized algorithms both
  need `Θ(n²/log n)` cut queries. The lower bound holds on connected graphs, even if some minimum
  `k`-cut has exactly three singleton parts (Corollary 28, `three_singleton_hard`).
- **Quantum algorithm** (Theorem 2, `min3_quantum`). With adjacency arrays, a quantum algorithm finds a
  minimum 3-cut, its value and its crossing edges. It makes `Õ(√(mn))` queries if the degrees are
  known, and `Õ(n + √(mn))` if only an upper bound `m` on the number of edges is known.
- **Quantum lower bounds.** For infinitely many `n`, minimum 3-cut needs `Ω(n^(3/2))` queries on
  connected graphs with `Θ(n²)` edges (Theorem 20, `quantum_dense_lb`). For every large `n`, it needs
  `Ω(n)` queries on graphs with at most `n` edges (Proposition 22, `quantum_lb`).
- **Weighted graphs** (Proposition 29, `weighted_lb`). A deterministic algorithm for the value of a
  minimum 3-cut needs at least `binom(n, 2) - n` cut queries, and `binom(n, 2) + n` suffice.

## Reading the library

The statements are in `ExactKCut/`, one file for each part of the paper. The proofs are in
`ExactKCut/Proofs/`.

| File | Contents |
|---|---|
| `Basic` | cuts, `k`-partitions, sparsifiers |
| `CutQueries` | the cut-query model |
| `Preliminaries` | Section 2 |
| `ThreeCut` | Section 3, with Theorem 1 |
| `AtMostTwoSingletons` | Section 3.6, with Theorem 18 |
| `AdjacencyArrays` | the quantum model |
| `Quantum` | Section 4, with Theorems 2 and 20 |
| `FourOrMore` | Section 5, with Theorem 3 |
| `Weighted` | Section 6, with Proposition 29 |
| `Checks` | small facts that test the definitions |

## Build

```sh
lake exe cache get                      # compiled Mathlib, on a fresh clone
lake build
lake env lean scripts/AxiomAudit.lean   # fails on a `sorry` or a nonstandard axiom
```

The library uses Lean `v4.35.0-rc2`, Mathlib, and three libraries pinned in `lakefile.toml`:
[cut-query-complexity](https://github.com/troyjlee/cut-query-complexity),
[quantum-query-complexity](https://github.com/troyjlee/quantum-query-complexity) and
[quantum-query-problems](https://github.com/troyjlee/quantum-query-problems). The first build also
compiles the parts of these three that the proofs use.

## Verification

The library has no `sorry` and no axioms of its own. `scripts/AxiomAudit.lean` checks that every
declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. CI runs the build and this
check on every push.

Lean checks the proofs. Whether a statement says what the paper says is a matter of interpretation;
the [paper correspondence](docs/PAPER_CORRESPONDENCE.md) and the docstrings record each choice.

## How this was built

Troy Lee directed the work. The Lean code was written by Claude (Anthropic) in Claude Code, in December
2026. The target statements came first: the author approved them before any of them was proved, and they
have not changed since. The proofs were written in five stages with the author's `lean-loop` tool. For
each stage, a gate checked the build, the axioms, and that no target statement had changed, and then
Codex (OpenAI) audited the work. The audit reports are not part of this repository.

## License and attribution

Apache License 2.0. Formalization by Troy Lee, with AI-assisted development using Claude and Codex.
[`CITATION.cff`](CITATION.cff) provides citation metadata for the software; please also cite the paper
for the mathematical results.
