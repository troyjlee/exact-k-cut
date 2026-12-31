import ExactKCut.Basic
import CutQueryComplexity.Model.Deterministic

/-!
# Section 6: the weighted problem is quadratically hard for deterministic algorithms

Target: Proposition 29. The answer to a query `S` is the total weight `H.cut S` crossing `S`.
-/

namespace ExactKCut

open CutQueryComplexity

/-- `H` is a complete graph with positive integer weights. -/
def IsPositiveIntegral {V : Type} [Fintype V] [DecidableEq V] (H : WeightedGraph V) : Prop :=
  ∀ u v, u ≠ v → ∃ a : ℕ, 0 < a ∧ H.w u v = a

/-- **Proposition 29** (`prop:weighted-lb`). First part: a deterministic algorithm that is correct on
complete graphs with positive integer weights makes at least `binom(n, 2) - n` queries on one of
them. Second part: `n + binom(n, 2)` queries suffice for all nonnegative real weights. -/
def Statement.weighted_lb : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ (b : ℕ) (T : DTree (Finset (Fin n)) ℝ ℝ b),
      (∀ H : WeightedGraph (Fin n), IsPositiveIntegral H → T.eval H.cut = wMinKCut H 3) →
        ∃ H : WeightedGraph (Fin n), IsPositiveIntegral H ∧ n.choose 2 ≤ T.cost H.cut + n) ∧
    (∃ T : DTree (Finset (Fin n)) ℝ ℝ (n + n.choose 2),
      ∀ H : WeightedGraph (Fin n), T.eval H.cut = wMinKCut H 3)

end ExactKCut
