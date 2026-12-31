import ExactKCut.Proofs.Candidates
import ExactKCut.Proofs.Preliminaries
import ExactKCut.Proofs.Programs
import CutQueryComplexity.Graph.ForestFacts
import CutQueryComplexity.SupportForest.Endpoint

/-!
# Lemmas 6 and 10: the low-cut certificate, and graphs with a small optimum

The certificate is a union of `r` forests, each a spanning forest of the edges that are left. The
library finds a spanning forest. A cut query to the graph of the remaining edges costs one query to
`G`, because the edges taken so far are known.
-/

set_option linter.unusedSectionVars false

namespace ExactKCut

open Finset CutQueryComplexity Checks SupportForest
open scoped Classical

section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem cutSize_sdiff_add {G J : SimpleGraph V} (h : J ≤ G) (S : Finset V) :
    cutSize G S = cutSize J S + cutSize (G \ J) S := by
  rw [← cutSize_sup disjoint_sdiff_self_right, sup_sdiff_cancel_right h]

/-- Adding a spanning forest of the remaining edges improves a certificate by one. -/
theorem IsCertificate.sup {r : ℕ} {G J F : SimpleGraph V} (h : IsCertificate r G J)
    (hF : IsSpanningForest (SimpleGraph.toWeighted (G \ J)) F) :
    IsCertificate (r + 1) G (J ⊔ F) := by
  have hle : F ≤ G \ J := by simpa using hF.1
  refine ⟨sup_le h.1 (hle.trans sdiff_le), fun S => ?_⟩
  have h1 := h.2 S
  have h2 := cutSize_sup (disjoint_sdiff_self_right.mono_right hle) S
  have h3 := cutSize_sdiff_add h.1 S
  have h4 := cutSize_sdiff_add hle S
  have h5 : 0 < cutSize (G \ J) S → 1 ≤ cutSize F S := by
    intro hpos
    have := hF.one_le_cut (S := S) (by rw [← cutSize_eq_cut]; exact_mod_cast hpos)
    rw [← cutSize_eq_cut] at this
    exact_mod_cast this
  omega

end

variable {n : ℕ}

/-- Add to `J ≤ G` a spanning forest of the other edges of `G`. -/
noncomputable def addForest (J : SimpleGraph (Fin n)) : Alg (Fin n) (SimpleGraph (Fin n)) :=
  (simulate (fun S (a : ℕ) => (a : ℝ) - cutSize J S) (exists_support_forest n).choose).map
    fun o => o.elim J fun out => J ⊔ edgeGraph out.edges

theorem eval_addForest {r : ℕ} {G J : SimpleGraph (Fin n)} (h : IsCertificate r G J) :
    IsCertificate (r + 1) G ((addForest J).eval (cutSize G)) := by
  have hread : (fun S => (cutSize G S : ℝ) - cutSize J S) =
      (SimpleGraph.toWeighted (G \ J)).cut := by
    funext S
    rw [← cutSize_eq_cut, cutSize_sdiff_add h.1 S, Nat.cast_add, add_sub_cancel_left]
  obtain ⟨out, h1, h2⟩ :=
    (exists_support_forest n).choose_spec.2 (SimpleGraph.toWeighted (G \ J))
  simp only [addForest, Prog.eval_map, eval_simulate, hread, h1]
  exact h.sup h2.isSpanningForest

theorem cost_addForest_le (J : SimpleGraph (Fin n)) (read : Finset (Fin n) → ℕ) :
    (addForest J).cost read ≤ n * (6 + 5 * Nat.clog 2 n) := by
  rw [addForest, Prog.cost_map]
  refine (cost_simulate_le _ _ _).trans ?_
  rw [forestBudget]
  nlinarith [Nat.zero_le (n * Nat.clog 2 n)]

/-- **Lemma 6**, the algorithm: `r` rounds, starting from the empty graph. -/
noncomputable def certify : ℕ → Alg (Fin n) (SimpleGraph (Fin n))
  | 0 => .pure ⊥
  | r + 1 => (certify r).bind addForest

theorem certify_spec (G : SimpleGraph (Fin n)) (r : ℕ) :
    (certify r).cost (cutSize G) ≤ r * (n * (6 + 5 * Nat.clog 2 n)) ∧
      IsCertificate r G ((certify r).eval (cutSize G)) := by
  induction r with
  | zero => exact ⟨by simp [certify], bot_le, by simp⟩
  | succ r ih =>
    rw [certify, Prog.cost_bind, Prog.eval_bind, Nat.succ_mul]
    exact ⟨Nat.add_le_add ih.1 (cost_addForest_le _ _), eval_addForest ih.2⟩

/-- **Lemma 6** (`lem:certificate`). -/
theorem certificate : Statement.certificate :=
  fun _ r _ => detSolvable_of_program (certify r) fun G _ => certify_spec G r

/-- On the graphs with `λ_k(G) < r`, the certificate gives a minimum `k`-cut and its value, if
`1 ≤ k ≤ n` and `r ≥ 1`. -/
theorem detSolvable_of_minKCut_lt {k r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 1 ≤ r) :
    DetSolvable (V := Fin n) (fun G => minKCut G k < r) (IsAnswer (k := k))
      (r * (n * (6 + 5 * Nat.clog 2 n))) := by
  choose ans hans using fun J : SimpleGraph (Fin n) => exists_isAnswer (k := k) J hk (by simpa)
  refine detSolvable_of_program ((certify r).map ans) fun G hG => ?_
  obtain ⟨h1, h2⟩ := certify_spec G r
  rw [Prog.cost_map, Prog.eval_map]
  obtain ⟨h3, h4⟩ := optimizer_transfer _ k r G _ hr h2 hG
  exact ⟨h1, h4 _ (hans _).1, (hans _).2.trans h3⟩

/-- **Lemma 10** (`lem:base-case`). -/
theorem base_case : Statement.base_case := by
  refine ⟨base_case_bound, 63, fun n hn d hd => ⟨3 * (n * (6 + 5 * Nat.clog 2 n)), ?_, ?_⟩⟩
  · have h1 := one_le_log hn
    have h2 := clog_le_log (show 2 ≤ n by omega)
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · obtain ⟨T, hT⟩ := detSolvable_of_minKCut_lt (k := 3) (r := 3) (by norm_num) hn (by norm_num)
    refine ⟨T, fun ⟨G, hG⟩ => hT ⟨G, ?_⟩⟩
    have h := base_case_bound _ G (by simpa)
    rw [secondDeg, hG] at h
    omega

end ExactKCut
