import ExactKCut.AdjacencyArrays

/-!
# Section 4: quantum adjacency-array algorithms and lower bounds

Targets: Theorem 2, Lemma 19, Theorem 20, Corollary 21, Proposition 22. The number of edges `m`
enters through the supplied degrees: `∑ v, d v = 2 * m`.
-/

namespace ExactKCut

open Finset
open scoped Classical

/-- The output of Theorem 2: a minimum `k`-cut, its value, and its crossing edges. -/
def IsAnswerWithEdges {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (G : SimpleGraph V)
    (o : (KPartition V k × ℕ) × Finset (Sym2 V)) : Prop :=
  IsAnswer G o.1 ∧ o.2 = crossing G o.1.1

namespace Statement

/-- **Theorem 2** (`thm:min3-quantum`), for every failure exponent `c`.

*Supplied degrees:* for every degree sequence `d` there is an algorithm for all graphs with degrees
`d` and all orders of their adjacency arrays. *Charged degrees:* the algorithm knows `n` and an
upper bound `m` on the number of edges. -/
def min3_quantum : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (C : ℝ) (a : ℕ), ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ,
    (∀ d : Fin n → ℕ, ∑ v, d v = 2 * m →
      ∃ q : ℕ, (q : ℝ) ≤ C * √(m * n) * Real.log n ^ a ∧
        QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
          (fun I => IsAnswerWithEdges (k := 3) I.graph) ((n : ℝ) ^ (-c)) q) ∧
    (∃ q : ℕ, (q : ℝ) ≤ C * (n + √(m * n)) * Real.log n ^ a ∧
      QuantumSolvable {I : Σ d, ArrayInput n d | ∑ v, I.1 v ≤ 2 * m} (fun I => I.2.readCharged)
        (fun I => IsAnswerWithEdges (k := 3) I.2.graph) ((n : ℝ) ^ (-c)) q)

/-- **Lemma 19** (`lem:quantum-pair-recovery`), with error at most `δ` in both cases.
`none` stands for `OVERFLOW`. -/
def quantum_pair_recovery : Prop :=
  ∃ C : ℝ, ∀ (n m : ℕ) (d : Fin n → ℕ) (Q : Finset (Sym2 (Fin n))) (L : ℕ) (δ : ℝ),
    ∑ v, d v = 2 * m → 1 ≤ L → 0 < δ → δ < 1 / 2 →
      ∃ q : ℕ, (q : ℝ) ≤ C * √(m * L) * Real.log (1 / δ) ∧
        QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
          (fun I o => o = if #(edges I.graph ∩ Q) ≤ L then some (edges I.graph ∩ Q) else none) δ q

/-- **Theorem 20** (`thm:quantum-dense-lb`). For infinitely many `n` there are a degree sequence
`d` with `Θ(n²)` edges and a family `𝒳` of connected graphs with degrees `d` on which each of the
three outputs needs `Ω(n^{3/2})` queries: the value, an optimal partition, the crossing edges of an
optimal partition. -/
def quantum_dense_lb : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ ∃ (d : Fin n → ℕ) (𝒳 : Set (ArrayInput n d)),
    c * n ^ 2 ≤ ∑ v, d v ∧ (∀ I ∈ 𝒳, I.graph.Connected) ∧
    QuantumNeeds 𝒳 ArrayInput.read (fun I (v : ℕ) => v = minKCut I.graph 3)
      (c * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    QuantumNeeds 𝒳 ArrayInput.read (fun I (P : KPartition (Fin n) 3) => IsMinKCut I.graph P)
      (c * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    QuantumNeeds 𝒳 ArrayInput.read
      (fun I F => ∃ P : KPartition (Fin n) 3, IsMinKCut I.graph P ∧ F = crossing I.graph P)
      (c * (n : ℝ) ^ (3 / 2 : ℝ))

/-- **Corollary 21** (`cor:quantum-mincut-dense`): the same for the value of a global minimum cut,
which is the minimum 2-cut. -/
def quantum_mincut_dense : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ ∃ (d : Fin n → ℕ) (𝒳 : Set (ArrayInput n d)),
    c * n ^ 2 ≤ ∑ v, d v ∧ (∀ I ∈ 𝒳, I.graph.Connected) ∧
    QuantumNeeds 𝒳 ArrayInput.read (fun I (v : ℕ) => v = minKCut I.graph 2)
      (c * (n : ℝ) ^ (3 / 2 : ℝ))

/-- **Proposition 22** (`prop:quantum-lb`). For every large `n` there is a supplied degree sequence,
with at most `n` edges, for which the value of a minimum 3-cut needs `Ω(n)` queries. -/
def quantum_lb : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ d : Fin n → ℕ, ∑ v, d v ≤ 2 * n ∧
    QuantumNeeds (Set.univ : Set (ArrayInput n d)) ArrayInput.read
      (fun I (v : ℕ) => v = minKCut I.graph 3) (c * n)

end Statement

end ExactKCut
