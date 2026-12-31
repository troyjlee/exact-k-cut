import ExactKCut.Preliminaries
import CommunicationComplexity.Protocol.Deterministic

/-!
# Section 5: nearly quadratic complexity for every fixed `k ≥ 4`

Targets: Theorem 3, Lemmas 24–27, Corollary 28.
-/

namespace ExactKCut

open Finset CutQueryComplexity
open scoped Classical

/-- The graph `Γ_t(x, y)` on `A ⊕ B ⊕ C`, three copies of `Fin t`: the public matching `aᵢ cᵢ`,
Alice's edges `aᵢ bⱼ` for `(i, j) ∈ x`, and Bob's edges `bⱼ cᵢ` for `(i, j) ∈ y`. -/
def triangleGraph (t : ℕ) (x y : Finset (Fin t × Fin t)) : SimpleGraph (Fin t ⊕ Fin t ⊕ Fin t) :=
  SimpleGraph.fromRel fun
    | .inl i, .inr (.inr i') => i = i'
    | .inl i, .inr (.inl j) => (i, j) ∈ x
    | .inr (.inl j), .inr (.inr i) => (i, j) ∈ y
    | _, _ => False

/-- **Definition 6.** `L` is one of Li's gadget graphs `L_{k,M}(F)`. The vertices `B` of `F` are
the base vertices, and `W` holds the `M` vertices of the added clique. Each base vertex `v` has
`|B| - d_F(v)` neighbours in `W`, chosen arbitrarily. -/
structure IsLiGadget {B W : Type} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] (k : ℕ)
    (F : SimpleGraph B) (L : SimpleGraph (B ⊕ W)) : Prop where
  /-- `M ≥ k² p`. -/
  large : k ^ 2 * Fintype.card B ≤ Fintype.card W
  /-- Between base vertices, `L` is `F`. -/
  base : ∀ u v, L.Adj (.inl u) (.inl v) ↔ F.Adj u v
  /-- The new vertices form a clique. -/
  clique : ∀ u v, L.Adj (.inr u) (.inr v) ↔ u ≠ v
  /-- Every base vertex has degree `p = |B|` in `L`. -/
  attach : ∀ v, deg F v + #{w | L.Adj (.inl v) (.inr w)} = Fintype.card B

/-- Exact minimum `k`-cut on the class `𝒢` has deterministic algorithms with `O(n²/log n)` cut
queries, returning a partition and its value. -/
def NearQuadraticUpper (k : ℕ) (𝒢 : ∀ n, SimpleGraph (Fin n) → Prop) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, k ≤ n → ∃ q : ℕ, (q : ℝ) ≤ C * (n ^ 2 / Real.log n) ∧
    DetSolvable (𝒢 n) (IsAnswer (k := k)) q

/-- On the class `𝒢`, every algorithm with error at most `1/3` that outputs the value `λ_k`, and
every such algorithm that outputs a minimum `k`-cut, needs `Ω(n²/log n)` cut queries. Randomized
algorithms include the deterministic ones. -/
def NearQuadraticLower (k : ℕ) (𝒢 : ∀ n, SimpleGraph (Fin n) → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℕ,
    (RandSolvable (𝒢 n) (fun G (v : ℕ) => v = minKCut G k) (1 / 3) q ∨
      RandSolvable (𝒢 n) (fun G (P : KPartition (Fin n) k) => IsMinKCut G P) (1 / 3) q) →
    c * (n ^ 2 / Real.log n) ≤ q

namespace Statement

/-- **Lemma 24** (`lem:triangle-lb`), for the family of graphs `Γ_t(x, y)` with `t ≥ 2`. -/
def triangle_lb : Prop :=
  (∀ (t : ℕ) (x y : Finset (Fin t × Fin t)), (triangleGraph t x y).CliqueFree 3 ↔ Disjoint x y) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 2 ≤ t → ∀ q : ℕ,
    RandSolvable (fun G => ∃ x y, G = triangleGraph t x y)
      (fun G (b : Bool) => b = true ↔ ¬ G.CliqueFree 3) (1 / 3) q →
    c * (t ^ 2 / Real.log t) ≤ q) ∧
  (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℕ,
    RandSolvable (V := Fin n) AllGraphs
      (fun G (b : Bool) => b = true ↔ ¬ G.CliqueFree 3) (1 / 3) q →
    c * (n ^ 2 / Real.log n) ≤ q)

/-- **Lemma 25** (`lem:li-reduction`), for a nonempty base graph. The threshold
`(k-1)p - binom(k-1, 2)` is written without subtraction. -/
def li_reduction : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] (k : ℕ)
    (F : SimpleGraph B) (L : SimpleGraph (B ⊕ W)),
    2 ≤ k → 1 ≤ Fintype.card B → IsLiGadget k F L →
      L.Connected ∧
      (¬ F.CliqueFree (k - 1) ↔
        minKCut L k + (k - 1).choose 2 = (k - 1) * Fintype.card B)

/-- **Lemma 26** (`lem:query-preservation`). The edges of the base graph are split into a public
set `E₀`, Alice's set `x` and Bob's set `y`. For a fixed choice `L F` of Li's gadget for every base
graph `F`, a deterministic cut-query algorithm with `q` queries becomes a protocol with the same
output that communicates `O(p log p)` bits of preprocessing and `O(log (p + M))` bits per query. -/
def query_preservation : Prop :=
  ∃ C : ℝ, ∀ k p M : ℕ, 2 ≤ k → k ^ 2 * p ≤ M →
    ∃ L : SimpleGraph (Fin p) → SimpleGraph (Fin p ⊕ Fin M), (∀ F, IsLiGadget k F (L F)) ∧
      ∀ (E₀ : SimpleGraph (Fin p)) (O : Type) (q : ℕ) (T : DTree (Finset (Fin p ⊕ Fin M)) ℕ O q),
        ∃ π : CommunicationComplexity.Protocol (SimpleGraph (Fin p)) (SimpleGraph (Fin p)) O,
          (π.depth : ℝ) ≤ C * (p * Real.log (p + 1) + q * Real.log (p + M)) ∧
          ∀ x y : SimpleGraph (Fin p), Disjoint E₀ x → Disjoint E₀ y → Disjoint x y →
            π.run x y = T.eval (cutSize (L (E₀ ⊔ x ⊔ y)))

/-- **Lemma 27** (`lem:kge4-lb`): the lower bound, on connected graphs. -/
def kge4_lb : Prop :=
  ∀ k : ℕ, 4 ≤ k → NearQuadraticLower k fun _ G => G.Connected

/-- **Theorem 3** (`thm:main-lb`): `Θ(n²/log n)` for every fixed `k ≥ 4`. The upper bound is for all
simple graphs, the lower bound already for connected ones. -/
def main_lb : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    NearQuadraticUpper k (fun _ => AllGraphs) ∧ NearQuadraticLower k fun _ G => G.Connected

/-- **Corollary 28** (`cor:three-singleton-hard`): `Θ(n²/log n)` on the connected graphs that have a
minimum `k`-cut with exactly three singleton parts. -/
def three_singleton_hard : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    let 𝒢 : ∀ n, SimpleGraph (Fin n) → Prop := fun n G =>
      G.Connected ∧ ∃ P : KPartition (Fin n) k, IsMinKCut G P ∧ #P.singletons = 3
    NearQuadraticUpper k 𝒢 ∧ NearQuadraticLower k 𝒢

end Statement

end ExactKCut
