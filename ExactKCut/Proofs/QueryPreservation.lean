import ExactKCut.FourOrMore
import ExactKCut.Proofs.Communication
import ExactKCut.Proofs.Programs

/-!
# Lemma 26: Li's reduction preserves queries

The edges of the base graph `F` are split into a public set, Alice's edges and Bob's edges. Once the
players know all degrees of `F`, they agree on the edges that the gadget adds to `F`. Then the
answer to a cut query depends on one number of each player: how many of their own edges cross the
cut.
-/

namespace ExactKCut

open Finset CutQueryComplexity CommunicationComplexity MatVecLowerBound
open scoped Classical

variable {p : ℕ}

/-- The edges that Li's gadget adds to a base graph with degrees `d`: those of a clique on `M` new
vertices, and those from each base vertex `v` to the first `p - d v` new vertices. -/
def attachment (p M : ℕ) (d : Fin p → ℕ) : SimpleGraph (Fin p ⊕ Fin M) :=
  SimpleGraph.fromRel fun
    | .inr _, .inr _ => True
    | .inl v, .inr w => (w : ℕ) < p - d v
    | _, _ => False

/-- Li's gadget graph for `F`, with this choice of the edges between base and clique vertices. -/
noncomputable def gadget (M : ℕ) (F : SimpleGraph (Fin p)) : SimpleGraph (Fin p ⊕ Fin M) :=
  F.map Function.Embedding.inl ⊔ attachment p M (deg F)

theorem isLiGadget_gadget {k M : ℕ} (hk : 1 ≤ k) (hM : k ^ 2 * p ≤ M) (F : SimpleGraph (Fin p)) :
    IsLiGadget k F (gadget M F) := by
  refine ⟨by simpa using hM, fun u v => ?_, fun u v => ?_, fun v => ?_⟩
  · simp [gadget, attachment]
  · simp [gadget, attachment]
  · have hdeg := deg_lt_card F v
    rw [Fintype.card_fin] at hdeg ⊢
    have hpM : p ≤ M := le_trans (Nat.le_mul_of_pos_left p (by positivity)) hM
    have h : #{w | (gadget M F).Adj (.inl v) (.inr w)} = #{w : Fin M | (w : ℕ) < p - deg F v} :=
      congrArg card (by ext w; simp [gadget, attachment])
    rw [h, Fin.card_filter_val_lt]
    omega

/-- The answer to a cut query on the gadget, for a base graph with three edge-disjoint parts. -/
theorem cutSize_gadget {M : ℕ} {E₀ x y : SimpleGraph (Fin p)} (h₁ : Disjoint E₀ x)
    (h₂ : Disjoint E₀ y) (h₃ : Disjoint x y) (S : Finset (Fin p ⊕ Fin M)) :
    cutSize (gadget M (E₀ ⊔ x ⊔ y)) S = cutSize E₀ {v | .inl v ∈ S} + cutSize x {v | .inl v ∈ S} +
      cutSize y {v | .inl v ∈ S} +
      cutSize (attachment p M fun v => deg E₀ v + deg x v + deg y v) S := by
  have hF (T) : cutSize (E₀ ⊔ x ⊔ y) T = cutSize E₀ T + cutSize x T + cutSize y T := by
    rw [cutSize_sup (disjoint_sup_left.mpr ⟨h₂, h₃⟩), cutSize_sup h₁]
  have hdeg : deg (E₀ ⊔ x ⊔ y) = fun v => deg E₀ v + deg x v + deg y v := funext fun v => hF {v}
  have hdisj : Disjoint ((E₀ ⊔ x ⊔ y).map (Function.Embedding.inl (β := Fin M)))
      (attachment p M (deg (E₀ ⊔ x ⊔ y))) := by
    rw [disjoint_iff_inf_le]
    rintro (u | w) (v | w') <;> simp [attachment]
  rw [gadget, cutSize_sup hdisj, cutSize_map, hF, hdeg]
  rfl

/-- `⌈log₂ (p + 1)⌉ ≤ 3 ln (p + 1)`. -/
theorem bitLen_le (p : ℕ) : (bitLen p : ℝ) ≤ 3 * Real.log (p + 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [bitLen]
  · exact_mod_cast clog_le_log (show 2 ≤ p + 1 by omega)

/-- **Lemma 26**, for an algorithm whose queries `i` are answered by the gadget's answer to the cut
query `σ i` plus a known number `f i`. -/
theorem exists_protocol_gadget {M q : ℕ} (hpM : p ≤ M) {I O : Type} (E₀ : SimpleGraph (Fin p))
    (σ : I → Finset (Fin p ⊕ Fin M)) (f : I → ℕ) (T : DTree I ℕ O q) :
    ∃ π : Protocol (SimpleGraph (Fin p)) (SimpleGraph (Fin p)) O,
      (π.depth : ℝ) ≤ 12 * (p * Real.log (p + 1) + q * Real.log (p + M)) ∧
      ∀ x y, Disjoint E₀ x → Disjoint E₀ y → Disjoint x y →
        π.run x y = T.eval fun i => cutSize (gadget M (E₀ ⊔ x ⊔ y)) (σ i) + f i := by
  -- the players exchange the degrees in their own graphs
  let pre : Protocol (SimpleGraph (Fin p)) (SimpleGraph (Fin p)) (Fin p → ℕ) :=
    (aliceVec (bitLen p) deg).bind fun d => (bobVec (bitLen p) deg).map
      fun d' v => deg E₀ v + d v + d' v
  have hlt (G : SimpleGraph (Fin p)) (v) : deg G v < 2 ^ bitLen p :=
    ((deg_lt_card G v).trans_eq (Fintype.card_fin p)).trans (lt_two_pow_bitLen p)
  have hrun (x y) : pre.run x y = fun v => deg E₀ v + deg x v + deg y v := by
    simp only [pre, Protocol.run_bind, Protocol.run_map, run_aliceVec _ _ _ _ (hlt x),
      run_bobVec _ _ _ _ (hlt y)]
  have hdepth : pre.depth ≤ p * bitLen p + p * bitLen p := by
    refine (Protocol.depth_bind_le _ _ fun d => ?_).trans
      (Nat.add_le_add_right (depth_aliceVec_le _ _) _)
    rw [Protocol.depth_map]
    exact depth_bobVec_le _ _
  obtain ⟨π, hd, hπ⟩ := exists_protocol pre
    (fun d i => cutSize E₀ {v | .inl v ∈ σ i} + cutSize (attachment p M d) (σ i) + f i)
    (a := fun x i => cutSize x {v | .inl v ∈ σ i}) (b := fun y i => cutSize y {v | .inl v ∈ σ i})
    (fun x i => cutSize_lt _ _) (fun y i => cutSize_lt _ _) T
  refine ⟨π, ?_, fun x y h₁ h₂ h₃ => ?_⟩
  · rw [Fintype.card_fin] at hd
    have h1 : (π.depth : ℝ) ≤ 2 * p * bitLen p + 4 * q * bitLen p := by
      have : π.depth ≤ 2 * p * bitLen p + 4 * q * bitLen p := by
        refine hd.trans ((Nat.add_le_add_right hdepth _).trans_eq ?_)
        ring
      exact_mod_cast this
    have h2 := bitLen_le p
    have h3 : Real.log (p + 1) ≤ Real.log (p + M) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simpa using Real.log_natCast_nonneg M
      · have : (1 : ℝ) ≤ M := by exact_mod_cast hp.trans_le hpM
        exact Real.log_le_log (by positivity) (by linarith)
    have h4 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have h5 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h6 : 0 ≤ Real.log (p + 1) := Real.log_nonneg (by linarith)
    calc (π.depth : ℝ) ≤ 2 * p * bitLen p + 4 * q * bitLen p := h1
      _ ≤ 2 * p * (3 * Real.log (p + 1)) + 4 * q * (3 * Real.log (p + M)) := by
          gcongr
          exact h2.trans (by gcongr)
      _ ≤ 12 * (p * Real.log (p + 1) + q * Real.log (p + M)) := by nlinarith [mul_nonneg h4 h6]
  · rw [hπ, hrun]
    congr 1
    funext i
    rw [cutSize_gadget h₁ h₂ h₃]
    ring

/-- **Lemma 26** (`lem:query-preservation`). -/
theorem query_preservation : Statement.query_preservation := by
  refine ⟨12, fun k p M hk hM => ⟨gadget M, isLiGadget_gadget (by omega) hM,
    fun E₀ O q T => ?_⟩⟩
  have hpM : p ≤ M := le_trans (Nat.le_mul_of_pos_left p (by positivity)) hM
  simpa using exists_protocol_gadget hpM E₀ id (fun _ => 0) T

end ExactKCut
