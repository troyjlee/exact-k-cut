import ExactKCut.ThreeCut

/-!
# Section 3.6: fixed `k`, when some optimum has at most two singleton parts

Target: Theorem 18.
-/

namespace ExactKCut

open Finset
open scoped Classical

/-- Some minimum `k`-cut of `G` has at most two singleton parts. -/
def HasOptimumWithAtMostTwoSingletons {V : Type} [Fintype V] [DecidableEq V] (k : ℕ)
    (G : SimpleGraph V) : Prop :=
  ∃ P : KPartition V k, IsMinKCut G P ∧ #P.singletons ≤ 2

/-- **Theorem 18** (`thm:two-singleton-promise`). The constants `C` and `a` depend on `k` and on
the failure exponent `c`. For `k = 3` and `n ≥ 4` the promise always holds. -/
def Statement.two_singleton_promise : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ c : ℝ, 0 < c → ∃ (C : ℝ) (a : ℕ), ∀ n : ℕ, k ≤ n →
    ∃ q : ℕ, (q : ℝ) ≤ C * n * Real.log n ^ a ∧
      RandSolvable (V := Fin n) (HasOptimumWithAtMostTwoSingletons k) (IsAnswer (k := k))
        ((n : ℝ) ^ (-c)) q

end ExactKCut
