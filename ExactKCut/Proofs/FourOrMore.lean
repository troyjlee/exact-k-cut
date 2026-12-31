import ExactKCut.Proofs.LiGadget
import ExactKCut.Proofs.LowerBound
import ExactKCut.Proofs.Reconstruction

/-!
# Lemma 27 and Theorem 3: `Θ(n² / log n)` queries for every fixed `k ≥ 4`

The base graph of Li's gadget is `Γ_t(x, y)` together with `k - 4` public vertices that are joined
to all other vertices. It has a `(k-1)`-clique if and only if `Γ_t(x, y)` has a triangle. The added
clique of the gadget takes up all remaining vertices, so the paper's isolated vertices, which make
up for rounding, are not needed.
-/

namespace ExactKCut

open Finset Checks
open scoped Classical

variable {U V : Type}

/-- All edges at the vertices outside the range of `φ`. -/
def cone (φ : U ↪ V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u ∉ Set.range φ ∨ v ∉ Set.range φ)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem not_cone_adj (φ : U ↪ V) (u v : U) : ¬(cone φ).Adj (φ u) (φ v) := by simp [cone]

/-- If `m` new vertices are joined to each other and to all vertices of `G`, then a `(j + m)`-clique
exists if and only if `G` has a `j`-clique. -/
theorem cliqueFree_cone_iff [Fintype U] [Fintype V] [DecidableEq V] (φ : U ↪ V)
    (G : SimpleGraph U) {m : ℕ} (hm : Fintype.card V = Fintype.card U + m) (j : ℕ) :
    (cone φ ⊔ G.map φ).CliqueFree (j + m) ↔ G.CliqueFree j := by
  set A : Finset V := (univ.map φ)ᶜ with hA
  have hmem (v : V) : v ∈ A ↔ v ∉ Set.range φ := by simp [hA]
  have hcard : #A = m := by
    rw [hA, card_compl, card_map, card_univ, hm, Nat.add_sub_cancel_left]
  constructor
  · intro h s hs
    refine h (s.map φ ∪ A) ⟨fun a ha b hb hab => ?_, ?_⟩
    · by_cases h1 : a ∉ Set.range φ ∨ b ∉ Set.range φ
      · exact .inl ⟨hab, h1⟩
      · push Not at h1
        obtain ⟨⟨u, rfl⟩, v, rfl⟩ := h1
        simp only [coe_union, Set.mem_union, mem_coe, hmem, Set.mem_range_self, not_true,
          or_false, mem_map' φ] at ha hb
        exact .inr (SimpleGraph.map_adj_apply.mpr (hs.isClique ha hb fun h => hab (by rw [h])))
    · rw [card_union_of_disjoint, card_map, hs.card_eq, hcard]
      refine disjoint_left.mpr fun v hv hvA => (hmem v).mp hvA ?_
      obtain ⟨u, -, rfl⟩ := mem_map.mp hv
      exact ⟨u, rfl⟩
  · intro h s hs
    set s' : Finset U := {u | φ u ∈ s} with hs'
    have hle : j ≤ #s' := by
      have h1 : s ⊆ s'.map φ ∪ A := fun v hv => by
        by_cases hvA : v ∈ A
        · exact mem_union_right _ hvA
        · rw [hmem, not_not] at hvA
          obtain ⟨u, rfl⟩ := hvA
          exact mem_union_left _ (mem_map_of_mem φ (by simpa [hs'] using hv))
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      rw [hs.card_eq, card_map, hcard] at h2
      omega
    refine h.mono hle s' ⟨fun u hu v hv huv => ?_, rfl⟩
    simp only [hs', coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    have h3 := hs.isClique hu hv (φ.injective.ne huv)
    rcases h3 with h3 | h3
    · exact absurd h3 (not_cone_adj φ u v)
    · exact SimpleGraph.map_adj_apply.mp h3

/-- **Lemma 27** (`lem:kge4-lb`). -/
theorem kge4_lb : Statement.kge4_lb := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  set K := (4 + m) ^ 2 + 1 with hK
  refine nearQuadraticLower_of_family (N := 6 * K) (n₁ := 6 * K + 2 * K * m) (by positivity)
    fun n hn => ?_
  -- the numbers of vertices: `p` in the base graph and `n - p` in the added clique
  set t := n / (6 * K) with ht
  have ht1 : 1 ≤ t := (Nat.one_le_div_iff (by positivity)).mpr (by omega)
  set p := 3 * t + m with hp
  have hKp : K * p ≤ n := by
    have h1 : 6 * K * t ≤ n := Nat.mul_div_le n (6 * K)
    nlinarith
  have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_left p (by positivity)) hKp
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hpn
  have hM' : (4 + m) ^ 2 * p ≤ M := by
    rw [hK, add_mul, one_mul] at hKp
    omega
  obtain ⟨φ⟩ := exists_embedding (t := t) (V := Fin p) (by rw [Fintype.card_fin]; omega)
  have hne : Nonempty (Fin t ⊕ Fin t ⊕ Fin t) := ⟨.inl ⟨0, ht1⟩⟩
  let e : Fin p ⊕ Fin M ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨t, p, M, φ, cone φ, fun z => (gadget M (cone φ ⊔ (triangleGraph t z.1 z.2).map φ)).map e,
    fun v => v + (4 + m - 1).choose 2 ≠ (4 + m - 1) * p, le_rfl,
    le_trans (Nat.le_mul_of_pos_left p (by positivity)) hM', hM.ge, not_cone_adj φ,
    ⟨fun S => {u | e u ∈ S}, fun _ => 0, fun z S => cutSize_map_equiv e _ S⟩, fun z => ?_⟩
  have h := li_reduction (Fin p) (Fin M) (4 + m) _ _ (by omega) (by simp; omega)
    (isLiGadget_gadget (by omega) hM' (cone φ ⊔ (triangleGraph t z.1 z.2).map φ))
  refine ⟨(connected_map_equiv e).mpr h.1, ?_⟩
  rw [minKCut_map_equiv, ← triangleGraph_cliqueFree_iff, ← cliqueFree_cone_iff φ
    (triangleGraph t z.1 z.2) (m := m) (by rw [Fintype.card_fin, card_triangleVerts]) 3]
  have h2 := h.2
  rw [Fintype.card_fin, show 4 + m - 1 = 3 + m by omega] at h2
  rw [show 4 + m - 1 = 3 + m by omega]
  exact (not_congr h2).symm.trans not_not

/-- **Theorem 3** (`thm:main-lb`). -/
theorem main_lb : Statement.main_lb := fun k hk => ⟨nearQuadraticUpper (by omega), kge4_lb k hk⟩

end ExactKCut
