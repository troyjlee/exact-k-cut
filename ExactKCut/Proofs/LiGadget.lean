import ExactKCut.FourOrMore
import ExactKCut.Proofs.Partitions

/-!
# Lemma 25: Li's gadget

A `k`-partition of the gadget either splits the added clique `W`, and then costs more than
`(k-1) p`, or keeps `W` in one part. In the second case let `R` be the set of base vertices in the
other `k - 1` parts. Counting degrees in `R` bounds the cost from below by
`(k-1) p - binom(k-1, 2)`, and equality forces `R`, which has at least `k - 1` vertices, to be a
clique.
-/

namespace ExactKCut

open Finset Checks
open scoped Classical

theorem two_mul_choose_two (K : ℕ) : 2 * K.choose 2 + K = K * K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    linarith

variable {B W : Type} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] {k K : ℕ}
  {F : SimpleGraph B} {L : SimpleGraph (B ⊕ W)}

/-- Splitting a clique with `M` vertices cuts at least `M - 1` edges. -/
theorem card_le_cost_add_one (hL : ∀ u v, L.Adj (.inr u) (.inr v) ↔ u ≠ v)
    (P : KPartition (B ⊕ W) K) {w₀ w₁ : W} (h : P.label (.inr w₀) ≠ P.label (.inr w₁)) :
    Fintype.card W ≤ cost L P + 1 := by
  have h1 := card_le_cutSize_add (G := L) Function.Embedding.inr ⊥
    (fun u v huv _ => (hL u v).mpr huv) (S := P.part (P.label (.inr w₀))) (u := w₀) (v := w₁)
    (by simp) (by simpa using h.symm)
  have h2 := cutSize_part_le_cost L P (P.label (.inr w₀))
  rw [edges_bot, card_empty] at h1
  omega

namespace IsLiGadget

/-- Every base vertex has degree `p`. -/
theorem deg_inl (hL : IsLiGadget k F L) (v : B) : deg L (.inl v) = Fintype.card B := by
  rw [← hL.attach v, deg_eq_degIn, deg_eq_degIn, degIn, degIn, card_filter, Fintype.sum_sum_type,
    ← card_filter, ← card_filter]
  simp only [hL.base]

theorem connected (hL : IsLiGadget k F L) (hk : 1 ≤ k) (hB : 1 ≤ Fintype.card B) :
    L.Connected := by
  have hW : 0 < Fintype.card W := lt_of_lt_of_le (by positivity) hL.large
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hW
  have hr (w : W) : L.Reachable (.inr w₀) (.inr w) := by
    by_cases h : w₀ = w
    · rw [h]
    · exact ((hL.clique _ _).mpr h).reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inr w₀, ?_⟩
  rintro (v | w)
  · have h1 := hL.attach v
    have h2 := deg_lt_card F v
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #{w | L.Adj (.inl v) (.inr w)} by omega)
    exact (hr w).trans ((mem_filter_univ w).mp hw).symm.reachable
  · exact hr w

/-- The lower bound for a partition that keeps `W` in the part `i`, with the case of equality. -/
theorem le_cost_of_not_split (hL : IsLiGadget k F L) (P : KPartition (B ⊕ W) (K + 1))
    {i : Fin (K + 1)} (hi : ∀ w, P.label (.inr w) = i) :
    K * Fintype.card B ≤ cost L P + K.choose 2 ∧
      (cost L P + K.choose 2 = K * Fintype.card B → ¬ F.CliqueFree K) := by
  set R := (P.part i)ᶜ with hR
  -- `R` consists of base vertices
  set C : Finset B := {b | .inl b ∈ R} with hC
  have hRC : R = C.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (b | w)
    · simp [hC]
    · simp [hR, hi]
  have hcard : #R = #C := by rw [hRC, card_map]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hcard.trans_le (card_le_univ C))
  -- one vertex of each other part, and `s` more
  set x : Fin (K + 1) → ℕ := fun j => #(P.part j) - 1
  have hx (j) : #(P.part j) = x j + 1 := (Nat.sub_add_cancel (P.card_part_pos j)).symm
  set s := ∑ j ∈ univ.erase i, x j with hs
  have hr : #R = s + K := by
    have h := P.sum_compl_part i fun _ _ => 1
    simp only [sum_const, smul_eq_mul, mul_one] at h
    rw [hR, ← h, sum_congr rfl fun j _ => hx j, sum_add_distrib, sum_const,
      card_erase_of_mem (mem_univ i)]
    simp [hs]
  -- the edges inside the other parts
  have hown : ∑ v ∈ R, degIn L v (P.part (P.label v)) ≤ s * (s + 1) := by
    rw [hR, ← P.sum_compl_part i fun j v => degIn L v (P.part j), hs, sum_mul]
    refine sum_le_sum fun j hj => ?_
    have h1 : ∀ v ∈ P.part j, degIn L v (P.part j) ≤ x j := fun v hv => by
      rw [← degIn_erase]
      refine (degIn_le_card L v _).trans_eq ?_
      rw [card_erase_of_mem hv]
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [smul_eq_mul, hx, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hj) 1)
  -- the edges inside `R`
  have hin1 : ∀ v ∈ R, degIn L v R + 1 ≤ #R := fun v hv => by
    rw [← degIn_erase, ← card_erase_add_one hv]
    exact Nat.add_le_add_right (degIn_le_card L v _) 1
  have hin : ∑ v ∈ R, degIn L v R + #R ≤ #R * #R := by
    have h := sum_le_card_nsmul R _ _ hin1
    rwa [sum_add_distrib, ← card_eq_sum_ones, smul_eq_mul] at h
  -- all degrees are `p`
  have hdeg : ∑ v ∈ R, deg L v = #R * Fintype.card B := by
    rw [hRC, sum_map, card_map]
    simp [hL.deg_inl]
  have hcost := two_mul_cost_add L P i
  rw [← hR, sum_add_distrib, hdeg, hm, hr] at hcost
  rw [hr] at hin
  rw [hm, hr]
  have hK := two_mul_choose_two K
  constructor
  · nlinarith [Nat.zero_le (s * m)]
  · intro heq
    have htight : ∑ v ∈ R, (degIn L v R + 1) = ∑ v ∈ R, #R := by
      refine le_antisymm (sum_le_sum hin1) ?_
      rw [sum_add_distrib, ← card_eq_sum_ones, sum_const, smul_eq_mul, hr]
      nlinarith [Nat.zero_le (s * m)]
    have hall := (sum_eq_sum_iff_of_le hin1).mp htight
    have hclique : F.IsNClique #C C := by
      refine ⟨fun b hb b' hb' hne => ?_, rfl⟩
      have hb : Sum.inl b ∈ R := by simpa [hC] using hb
      have hb' : Sum.inl b' ∈ R := by simpa [hC] using hb'
      have h1 : R.erase (.inl b) ⊆ {w ∈ R | L.Adj (.inl b) w} := by
        refine (eq_of_subset_of_card_le (fun w hw => ?_) ?_).ge
        · obtain ⟨hw, hbw⟩ := mem_filter.mp hw
          exact mem_erase.mpr ⟨hbw.ne', hw⟩
        · have h2 := hall _ hb
          rw [degIn] at h2
          rw [card_erase_of_mem hb]
          omega
      exact (hL.base b b').mp (mem_filter.mp (h1 (mem_erase.mpr ⟨by simpa using hne.symm, hb'⟩))).2
    exact fun h => h.mono (by omega) C hclique

/-- Let `K ≥ 1` and `p ≥ 1`. Every partition into `k = K + 1` parts costs at least
`K p - binom(K, 2)`, and equality forces a `K`-clique in `F`. -/
theorem le_cost (hL : IsLiGadget (K + 1) F L) (hK : 1 ≤ K) (hB : 1 ≤ Fintype.card B)
    (P : KPartition (B ⊕ W) (K + 1)) :
    K * Fintype.card B ≤ cost L P + K.choose 2 ∧
      (cost L P + K.choose 2 = K * Fintype.card B → ¬ F.CliqueFree K) := by
  -- the clique `W` is large, so splitting it is too expensive
  have hM : K * Fintype.card B + 2 ≤ Fintype.card W := by
    refine le_trans ?_ hL.large
    nlinarith [Nat.mul_le_mul hB hK]
  have hW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  by_cases h : ∀ w, P.label (.inr w) = P.label (.inr (Classical.arbitrary W))
  · exact hL.le_cost_of_not_split P h
  · push Not at h
    obtain ⟨w, hw⟩ := h
    have := card_le_cost_add_one hL.clique P hw
    exact ⟨by omega, fun h => by omega⟩

/-- If `W` has at least two vertices, then isolating `K` base vertices `C` gives a partition with
exactly `K` singleton parts. It costs `K p`, minus the number of edges of `F` inside `C`. -/
theorem exists_isolating (hL : IsLiGadget k F L) (hW : 2 ≤ Fintype.card W) {C : Finset B}
    (hC : #C = K) : ∃ P : KPartition (B ⊕ W) (K + 1), #P.singletons = K ∧
      cost L P + #(edges F ∩ C.sym2) = K * Fintype.card B := by
  set S : Finset (B ⊕ W) := C.map Function.Embedding.inl with hSC
  have hS : #S = K := by rw [card_map, hC]
  have hS2 : 2 ≤ #Sᶜ := by
    refine hW.trans ?_
    rw [← card_univ, ← card_map Function.Embedding.inr]
    exact card_le_card fun v hv => by
      obtain ⟨w, -, rfl⟩ := mem_map.mp hv
      simp [hSC]
  have hne : Sᶜ.Nonempty := card_pos.mp (by omega)
  refine ⟨isolate S hS hne, card_singletons_isolate hS hne hS2, ?_⟩
  -- the edges of `L` inside `S` are those of `F` inside `C`
  have h1 : (edges F ∩ C.sym2).map (Function.Embedding.inl (β := W)).sym2Map =
      edges L ∩ S.sym2 := by
    refine Subset.antisymm (fun e he => ?_) fun e he => ?_
    · obtain ⟨e', he', rfl⟩ := mem_map.mp he
      induction e' with | _ a b
      rw [mem_inter, mem_edges, mk_mem_sym2_iff] at he'
      exact mem_inter.mpr ⟨mem_edges.mpr ((hL.base a b).mpr he'.1),
        mk_mem_sym2_iff.mpr ⟨mem_map_of_mem _ he'.2.1, mem_map_of_mem _ he'.2.2⟩⟩
    · induction e with | _ a b
      rw [mem_inter, mem_edges, mk_mem_sym2_iff] at he
      obtain ⟨hab, ha, hb⟩ := he
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      exact mem_map.mpr ⟨s(a', b'), mem_inter.mpr ⟨mem_edges.mpr ((hL.base a' b').mp hab),
        mk_mem_sym2_iff.mpr ⟨ha', hb'⟩⟩, rfl⟩
  have h2 : ∑ v ∈ S, deg L v = K * Fintype.card B := by
    rw [hSC, sum_map, ← hC]
    simp [hL.deg_inl]
  rw [cost_isolate, ← h2, sum_deg_eq L S, ← h1, card_map]

/-- Isolating the vertices of a `K`-clique of `F` costs at most `K p - binom(K, 2)`, the lower bound
of `le_cost`. -/
theorem exists_isolating_clique (hL : IsLiGadget k F L) (hW : 2 ≤ Fintype.card W) {C : Finset B}
    (hC : F.IsNClique K C) : ∃ P : KPartition (B ⊕ W) (K + 1), #P.singletons = K ∧
      cost L P + K.choose 2 ≤ K * Fintype.card B := by
  obtain ⟨P, hP, h⟩ := hL.exists_isolating hW hC.card_eq
  refine ⟨P, hP, (Nat.add_le_add_left ?_ _).trans h.le⟩
  rw [← hC.card_eq, ← Sym2.card_image_offDiag]
  refine card_le_card fun e he => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  rw [mem_offDiag] at hp
  exact mem_inter.mpr ⟨mem_edges.mpr (hC.isClique hp.1 hp.2.1 hp.2.2),
    mk_mem_sym2_iff.mpr ⟨hp.1, hp.2.1⟩⟩

end IsLiGadget

/-- **Lemma 25** (`lem:li-reduction`). -/
theorem li_reduction : Statement.li_reduction := by
  intro B W _ _ _ _ k F L hk hB hL
  refine ⟨hL.connected (by omega) hB, ?_⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  rw [Nat.add_sub_cancel]
  have hbound := hL.le_cost (by omega) hB
  have hW : 4 * Fintype.card B ≤ Fintype.card W :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)) hL.large
  have : Nonempty (KPartition (B ⊕ W) (K + 1)) := by
    rw [nonempty_kPartition_iff (by omega), Fintype.card_sum]
    have := hL.large
    nlinarith
  obtain ⟨P, -, hP⟩ := exists_isMinKCut L (k := K + 1)
  rw [← hP]
  refine ⟨fun h => ?_, (hbound P).2⟩
  obtain ⟨C, hC⟩ : ∃ C, F.IsNClique K C := by simpa [SimpleGraph.CliqueFree] using h
  obtain ⟨Q, -, hQ⟩ := hL.exists_isolating_clique (by omega) hC
  have h2 := minKCut_le L Q
  have h3 := (hbound P).1
  omega

end ExactKCut
