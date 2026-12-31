import ExactKCut.Checks
import ExactKCut.Proofs.Programs
import CutQueryComplexity.AllPairsSaving.SinglePairEndpoint

/-!
# Theorem 5: a cut sparsifier with near-linearly many queries

The paper quotes this theorem from Rubinstein, Schramm and Weinberg. The library proves a theorem of
this kind for weighted graphs and real answers, after Plevrakis, Ragavan and Weinberg. Its number of
queries, number of edges and failure probability are explicit expressions. Here it runs at accuracy
`γ / 2`, and those expressions are bounded.
-/

namespace ExactKCut

open Finset CutQueryComplexity Checks Probability WeightedGraph AllPairs AllPairsSaving
open scoped Classical

variable {n : ℕ}

theorem log_two_lt_log (hn : 2 ≤ n) : 0.69 < Real.log n := by
  have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
  linarith [Real.log_two_gt_d9]

theorem budgetLog_le (hn : 2 ≤ n) : (budgetLog n : ℝ) ≤ 11 * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (Nat.clog 2 (2 * n + 2) : ℝ) ≤ 3 * Real.log (2 * n + 2 : ℕ) :=
    clog_le_log (by omega)
  have h2 : Real.log (2 * n + 2 : ℕ) ≤ 3 * Real.log n := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 3), ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn')]
  have h3 := log_two_lt_log hn
  rw [budgetLog]
  push_cast
  linarith

theorem paramc_half_mul (V : Type) [Fintype V] (s γ : ℝ) (hγ : 0 < γ) :
    paramc V s (γ / 2) = 1 / γ ^ 2 * paramc V s (1 / 2) := by
  simp only [paramc]
  field_simp

/-- **Theorem 5** (`thm:rsw-sparsifier`). -/
theorem rsw_sparsifier : Statement.rsw_sparsifier := by
  intro c hc
  refine ⟨4840000 * (c + 8) + 2, 2, fun n γ hn hγ hγ1 => ?_⟩
  have hcard : 1 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ := log_two_lt_log hn
  have hL := budgetLog_le hn
  set ℓ := Real.log n
  have hγ2 : 1 ≤ 1 / γ ^ 2 := one_le_one_div (by positivity) (pow_le_one₀ hγ.le hγ1.le)
  let T := sparsify (V := Fin n) (paramρ (Fin n) c) (paramc (Fin n) c (γ / 2)) (paramR (Fin n) c)
    ⌈2 * paramc (Fin n) c (γ / 2) * (Fintype.card (Fin n) : ℝ) ^ 2⌉₊
    (capQ (Fin n) (paramρ (Fin n) c) (paramc (Fin n) c (γ / 2)))
  refine ⟨_, ?_, (T.substitute fun S => DTree.query S fun a : ℕ => DTree.pure (q := 0) (a : ℝ)).map
    fun o => o.getD (SimpleGraph.toWeighted (⊥ : SimpleGraph (Fin n))), fun ⟨G, _⟩ => ?_⟩
  · -- the number of queries
    have h1 := capQ_scale_le (Fin n) hcard hc.le (half_pos hγ) (by linarith)
    have h2 := capQ_public_le (Fin n) hcard hc.le
    rw [Fintype.card_fin] at h2
    have h3 : (budgetLog n : ℝ) ^ 2 ≤ (11 * ℓ) ^ 2 := by gcongr
    have h4 : 1 / (4 * (γ / 2) ^ 2) = 1 / γ ^ 2 := by
      congr 1
      ring
    rw [h4] at h1
    push_cast
    rw [mul_one]
    calc _ ≤ 1 / γ ^ 2 * (40000 * (c + 8) * n * (11 * ℓ) ^ 2) + 1 := by
          refine h1.trans ?_
          gcongr
          exact h2.trans (by gcongr)
      _ ≤ 1 / γ ^ 2 * (40000 * (c + 8) * n * (11 * ℓ) ^ 2) + 1 / γ ^ 2 * (2 * (n * ℓ ^ 2)) := by
          have : 1 ≤ 2 * (n * ℓ ^ 2) := by nlinarith
          gcongr
          exact one_le_mul_of_one_le_of_one_le hγ2 this
      _ = _ := by ring
  · -- the failure probability
    have hread : (fun S => (DTree.query S fun a : ℕ => DTree.pure (q := 0) (a : ℝ)).eval
        (cutSize G)) = (SimpleGraph.toWeighted G).cut := by
      funext S
      simp [cutSize_eq_cut]
    rw [RTree.successProb_eq, RTree.eval_map, RTree.eval_substitute, hread]
    have key := sparsify_whp (SimpleGraph.toWeighted G) hcard hc.le (half_pos hγ) (by linarith)
    rw [show (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n from
      Subsingleton.elim _ _] at key
    refine success_of_failure_le _ _ (by positivity) ?_
    rw [mass_map]
    refine (mass_mono _ fun o ho => ?_).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
    · -- a good output of the library's algorithm is good here
      rintro ⟨X, rfl, ⟨-, hX⟩, hm⟩
      refine ho ⟨fun S => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hX S
        rw [← cutSize_eq_cut] at h1 h2
        have h3 : (0 : ℝ) ≤ γ * cutSize G S := by positivity
        exact ⟨by rw [Option.getD_some]; linarith, by rw [Option.getD_some]; linarith⟩
      · obtain ⟨h1, h2⟩ := paramc_half_budget_bounds (Fin n) hcard hc.le
        rw [Fintype.card_fin] at h2
        have h3 : (X.edgeCount : ℝ) ≤
            4 * paramc (Fin n) c (γ / 2) * (Fintype.card (Fin n) - 1 : ℕ) +
              Fintype.card (Fin n) :=
          (Nat.cast_le.mpr hm).trans (Nat.floor_le (by
            rw [paramc_half_mul _ _ _ hγ]
            positivity))
        rw [paramc_half_mul _ _ _ hγ, Fintype.card_fin] at h3
        rw [Option.getD_some]
        have h4 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        calc _ ≤ 4 * (1 / γ ^ 2 * (32 * (c + 8) * (11 * ℓ))) * n + n := by
              refine h3.trans ?_
              gcongr
              exact h2.trans (by gcongr)
          _ ≤ 4 * (1 / γ ^ 2 * (32 * (c + 8) * (11 * ℓ))) * n + 1 / γ ^ 2 * (2 * ℓ) * n := by
              have : 1 ≤ 1 / γ ^ 2 * (2 * ℓ) :=
                one_le_mul_of_one_le_of_one_le hγ2 (by linarith)
              gcongr
              exact le_mul_of_one_le_left (by positivity) this
          _ = (1408 * (c + 8) + 2) * (n * ℓ / γ ^ 2) := by ring
          _ ≤ _ := by
              gcongr
              norm_num
    · rw [baseB, Fintype.card_fin]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

end ExactKCut
