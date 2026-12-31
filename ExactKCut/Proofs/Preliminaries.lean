import ExactKCut.Proofs.Counting

/-!
# Lemma 4 and Corollary 7
-/

namespace ExactKCut

open Finset Checks
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Three cut values give the number of edges between two disjoint sets. -/
theorem two_mul_card_between (G : SimpleGraph V) {X Y : Finset V} (h : Disjoint X Y) :
    2 * #(between G X Y) + cutSize G (X ∪ Y) = cutSize G X + cutSize G Y := by
  have hX := cutSize_add_sum_degIn G X
  have hY := cutSize_add_sum_degIn G Y
  have hXY := cutSize_add_sum_degIn G (X ∪ Y)
  simp only [degIn_union G _ h, sum_union h, sum_add_distrib] at hXY
  rw [sum_degIn_comm G Y X] at hXY
  rw [card_between G h]
  omega

/-- **Lemma 4** (`lem:basic-identities`). -/
theorem basic_identities : Statement.basic_identities := by
  intro V _ _ G
  refine ⟨fun k P => two_mul_cost G P, fun X Y h => two_mul_card_between G h, fun v T hv => ?_,
    fun u v P huv hu hv => ?_⟩
  · rw [insert_eq]
    exact two_mul_card_between G (disjoint_singleton_left.mpr hv)
  · have hdisj : Disjoint ({u} : Finset V) {v} := disjoint_singleton.mpr huv
    have h1 := two_mul_cost G P
    have h2 := two_mul_card_between G hdisj
    have h3 : P.part 2 = ({u} ∪ {v})ᶜ := by
      ext w
      have hwu : P.label w = 0 ↔ w = u := by rw [← P.mem_part, hu, mem_singleton]
      have hwv : P.label w = 1 ↔ w = v := by rw [← P.mem_part, hv, mem_singleton]
      simp only [P.mem_part, mem_compl, mem_union, mem_singleton, ← hwu, ← hwv]
      omega
    have h4 : #(between G {u} {v}) = if G.Adj u v then 1 else 0 := by
      rw [card_between G hdisj, sum_singleton, degIn, filter_singleton]
      split_ifs <;> rfl
    rw [Fin.sum_univ_three, hu, hv, h3, cutSize_compl] at h1
    rw [← h4, deg, deg]
    omega

/-- `G` and its certificate `J` give the same cost to a partition that costs less than `r` in one of
them. -/
theorem cost_eq_of_certificate {r : ℕ} {G J : SimpleGraph V}
    (h : ∀ S, min r (cutSize J S) = min r (cutSize G S)) (P : KPartition V k)
    (hP : cost G P < r ∨ cost J P < r) : cost J P = cost G P := by
  have h' : ∑ i, cutSize J (P.part i) = ∑ i, cutSize G (P.part i) := by
    refine sum_congr rfl fun i _ => ?_
    have h1 := h (P.part i)
    have h2 := cutSize_part_le_cost G P i
    have h3 := cutSize_part_le_cost J P i
    omega
  rw [← two_mul_cost, ← two_mul_cost] at h'
  omega

/-- **Corollary 7** (`cor:optimizer-transfer`). -/
theorem optimizer_transfer : Statement.optimizer_transfer := by
  rintro V _ _ k r G J - ⟨-, hJ⟩ hr
  rcases isEmpty_or_nonempty (KPartition V k) with hV | hV
  · exact ⟨by simp [minKCut], fun P => isEmptyElim P⟩
  obtain ⟨P, -, hP⟩ := exists_isMinKCut G (k := k)
  obtain ⟨Q, -, hQ⟩ := exists_isMinKCut J (k := k)
  have h1 := cost_eq_of_certificate hJ P (.inl (by omega))
  have h2 := minKCut_le J P
  have h3 := cost_eq_of_certificate hJ Q (.inr (by omega))
  have h4 := minKCut_le G Q
  refine ⟨by omega, fun R hR => ?_⟩
  rw [isMinKCut_iff] at hR ⊢
  have h5 := cost_eq_of_certificate hJ R (.inr (by omega))
  omega

end ExactKCut
