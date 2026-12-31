import ExactKCut.CutQueries

/-!
# Section 2: identities, sparsifier, certificate, pair recovery

Targets: Lemma 4, Theorem 5, Lemma 6, Corollary 7, Lemma 8.
-/

namespace ExactKCut

open Finset CutQueryComplexity
open scoped Classical

/-- `J` is a subgraph of `G`, agrees with `G` on every cut of size below `r`, and has at least `r`
edges in every other cut. -/
def IsCertificate {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (G J : SimpleGraph V) : Prop :=
  J ≤ G ∧ ∀ S, min r (cutSize J S) = min r (cutSize G S)

namespace Statement

/-- **Lemma 4** (`lem:basic-identities`), written without division or subtraction. -/
def basic_identities : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    -- the cost of a partition is half the sum of its shores
    (∀ (k : ℕ) (P : KPartition V k), 2 * cost G P = ∑ i, cutSize G (P.part i)) ∧
    -- three cut queries count the edges between disjoint sets
    (∀ X Y : Finset V, Disjoint X Y →
      2 * #(between G X Y) + cutSize G (X ∪ Y) = cutSize G X + cutSize G Y) ∧
    -- the edges between a vertex and a set
    (∀ (v : V) (T : Finset V), v ∉ T →
      2 * #(between G {v} T) + cutSize G (insert v T) = cutSize G {v} + cutSize G T) ∧
    -- the cost of isolating `u` and `v`
    (∀ (u v : V) (P : KPartition V 3), u ≠ v → P.part 0 = {u} → P.part 1 = {v} →
      cost G P + (if G.Adj u v then 1 else 0) = deg G u + deg G v)

/-- **Theorem 5** (`thm:rsw-sparsifier`), for every failure exponent `c`. -/
def rsw_sparsifier : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (C : ℝ) (a : ℕ), ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 →
    ∃ q : ℕ, (q : ℝ) ≤ C * (n / γ ^ 2) * Real.log n ^ a ∧
      RandSolvable (V := Fin n) AllGraphs
        (fun G H => IsSparsifier γ G H ∧ (H.edgeCount : ℝ) ≤ C * (n * Real.log n / γ ^ 2))
        ((n : ℝ) ^ (-c)) q

/-- **Lemma 6** (`lem:certificate`), with the explicit budget from its proof. -/
def certificate : Prop :=
  ∀ n r : ℕ, 1 ≤ r →
    DetSolvable (V := Fin n) AllGraphs (IsCertificate r) (r * (n * (6 + 5 * Nat.clog 2 n)))

/-- **Corollary 7** (`cor:optimizer-transfer`). -/
def optimizer_transfer : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k r : ℕ) (G J : SimpleGraph V),
    1 ≤ r → IsCertificate r G J → minKCut G k < r →
      minKCut J k = minKCut G k ∧ ∀ P : KPartition V k, IsMinKCut J P → IsMinKCut G P

/-- **Lemma 8** (`lem:pair-recovery`). The algorithm knows the degrees `d` and the pair set `Q`.
It does not know `M = |E ∩ Q|`, and its number of queries on `G` depends on `M`. -/
def pair_recovery : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (d : Fin n → ℕ) (Q : Finset (Sym2 (Fin n))),
    ∃ (b : ℕ) (T : DTree (Finset (Fin n)) ℕ (Finset (Sym2 (Fin n))) b),
      ∀ G : SimpleGraph (Fin n), deg G = d →
        T.eval (cutSize G) = edges G ∩ Q ∧
        (T.cost (cutSize G) : ℝ) ≤ C * (n + #(edges G ∩ Q) * Real.log n)

end Statement

end ExactKCut
