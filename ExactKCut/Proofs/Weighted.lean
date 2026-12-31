import ExactKCut.Weighted
import ExactKCut.Proofs.Counting
import CutQueryComplexity.Primitive.Learn
import Mathlib.NumberTheory.SiegelsLemma

/-!
# Proposition 29: the weighted problem

Consider the cuts that an algorithm queries on the complete graph with all weights `K`, together
with the cuts around single vertices. If there are fewer than `binom(n, 2)` of them, then some
nonzero integer change `z` of the weights does not affect any. The algorithm then gives the same
output for the weights `K + z`, but isolating the endpoints of an edge with `z > 0` is cheaper than
every 3-partition was before. The queries depend on `K`, and `K` must exceed the entries of `z`.
This is possible because `z` depends only on the set of cuts, and there are finitely many of these
sets.
-/

namespace ExactKCut

open Finset CutQueryComplexity
open scoped Classical

variable {n : ℕ}

/-- A nonempty set of fewer than `binom(n, 2)` cuts does not determine the weights: some integer
weights, at least one of them positive, give the value `0` to all these cuts. -/
theorem exists_weights {𝒬 : Finset (Finset (Fin n))} (h₀ : 𝒬.Nonempty) (h : #𝒬 < n.choose 2) :
    ∃ z : Fin n → Fin n → ℤ, (∀ u v, z u v = z v u) ∧ (∀ v, z v v = 0) ∧ (∃ a b, 0 < z a b) ∧
      ∀ S ∈ 𝒬, ∑ u ∈ S, ∑ v ∈ Sᶜ, z u v = 0 := by
  let E := {e : Sym2 (Fin n) // ¬e.IsDiag}
  let A : Matrix 𝒬 E ℤ := fun S e => ∑ u ∈ S.1, ∑ v ∈ S.1ᶜ, if s(u, v) = e.1 then 1 else 0
  have key (t : E → ℤ) (hAt : A.mulVec t = 0) (e : E) (he : 0 < t e) :
      ∃ z : Fin n → Fin n → ℤ, (∀ u v, z u v = z v u) ∧ (∀ v, z v v = 0) ∧ (∃ a b, 0 < z a b) ∧
        ∀ S ∈ 𝒬, ∑ u ∈ S, ∑ v ∈ Sᶜ, z u v = 0 := by
    refine ⟨fun u v => ∑ e : E, if s(u, v) = e.1 then t e else 0, fun u v => ?_, fun v => ?_, ?_,
      fun S hS => ?_⟩
    · simp only [Sym2.eq_swap]
    · refine sum_eq_zero fun e _ => ite_eq_right fun h => e.2 ?_
      rw [← h]
      exact Sym2.mk_isDiag_iff.mpr rfl
    · obtain ⟨e, hab⟩ := e
      induction e with | _ a b
      refine ⟨a, b, ?_⟩
      change 0 < ∑ e : E, if s(a, b) = e.1 then t e else 0
      rwa [sum_eq_single (⟨s(a, b), hab⟩ : E) (fun e' _ h => ite_eq_right
        fun h' : s(a, b) = e'.1 => h (Subtype.ext h'.symm)) (by simp), ite_eq_left rfl]
    · have := congrFun hAt ⟨S, hS⟩
      simp only [Matrix.mulVec, dotProduct, A, sum_mul, ite_mul, one_mul, zero_mul,
        Pi.zero_apply] at this
      exact ((sum_congr rfl fun u _ => sum_comm).trans sum_comm).trans this
  obtain ⟨t, ht, hAt, -⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rwa [Fintype.card_coe, Sym2.card_subtype_not_diag, Fintype.card_fin])
    (by simpa using h₀.card_pos)
  obtain ⟨e, he⟩ := Function.ne_iff.mp ht
  rcases lt_or_gt_of_ne he with he | he
  · exact key (-t) (by rw [Matrix.mulVec_neg, hAt, neg_zero]) e (by simpa using he)
  · exact key t hAt e he

/-- The complete graph in which the edge `uv` has weight `K + z u v`. -/
def shifted (K : ℕ) (z : Fin n → Fin n → ℤ) (hsymm : ∀ u v, z u v = z v u)
    (hz : ∀ u v, (z u v).natAbs < K) : WeightedGraph (Fin n) where
  w u v := if u = v then 0 else K + z u v
  symm u v := by simp only [eq_comm, hsymm u v]
  nonneg u v := by
    split_ifs
    · exact le_rfl
    · have := hz u v
      exact_mod_cast (show 0 ≤ (K : ℤ) + z u v by omega)
  diag v := by simp

section shifted

variable {K : ℕ} {z : Fin n → Fin n → ℤ} (hsymm : ∀ u v, z u v = z v u)
  (hz : ∀ u v, (z u v).natAbs < K)

theorem isPositiveIntegral_shifted : IsPositiveIntegral (shifted K z hsymm hz) := by
  intro u v huv
  have := hz u v
  refine ⟨((K : ℤ) + z u v).toNat, by omega, ?_⟩
  have h : (((K : ℤ) + z u v).toNat : ℤ) = K + z u v := Int.toNat_of_nonneg (by omega)
  simp only [shifted, huv, ite_false]
  exact_mod_cast h.symm

theorem shifted_cut (S : Finset (Fin n)) : (shifted K z hsymm hz).cut S =
    K * (#S * (n - #S)) + ((∑ u ∈ S, ∑ v ∈ Sᶜ, z u v : ℤ) : ℝ) := by
  have h : ∀ u ∈ S, ∀ v ∈ Sᶜ, (shifted K z hsymm hz).w u v = K + z u v := fun u hu v hv =>
    ite_eq_right fun h : u = v => mem_compl.mp hv (h ▸ hu)
  rw [WeightedGraph.cut, sum_congr rfl fun u hu => sum_congr rfl (h u hu)]
  simp only [sum_add_distrib, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by simpa using card_le_univ S)]
  push_cast
  ring

end shifted

/-- If all weights are `K`, then every 3-partition costs at least `K (2n - 3)`. -/
theorem le_wcost_shifted {K : ℕ} (hsymm : ∀ u v : Fin n, (0 : Fin n → Fin n → ℤ) u v = 0)
    (hz : ∀ u v : Fin n, ((0 : Fin n → Fin n → ℤ) u v).natAbs < K) (P : KPartition (Fin n) 3) :
    (K : ℝ) * (2 * n - 3) ≤ wcost (shifted K 0 hsymm hz) P := by
  have h1 := two_mul_wcost (shifted K 0 hsymm hz) P
  have h2 := P.sum_card_inter_part univ
  have h3 (i) : (1 : ℝ) ≤ #(P.part i) := by exact_mod_cast P.card_part_pos i
  simp only [univ_inter, card_univ, Fintype.card_fin, Fin.sum_univ_three] at h1 h2
  simp only [shifted_cut, Pi.zero_apply, sum_const_zero, Int.cast_zero, add_zero] at h1
  have h2 : (#(P.part 0) + #(P.part 1) + #(P.part 2) : ℝ) = n := by exact_mod_cast h2
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have key : (4 * n - 6 : ℝ) ≤ #(P.part 0) * (n - #(P.part 0)) + #(P.part 1) * (n - #(P.part 1)) +
      #(P.part 2) * (n - #(P.part 2)) := by
    rw [← h2]
    nlinarith [mul_nonneg (sub_nonneg.mpr (h3 0)) (sub_nonneg.mpr (h3 1)),
      mul_nonneg (sub_nonneg.mpr (h3 1)) (sub_nonneg.mpr (h3 2)),
      mul_nonneg (sub_nonneg.mpr (h3 0)) (sub_nonneg.mpr (h3 2))]
  nlinarith [mul_le_mul_of_nonneg_left key hK]

/-- Isolating `a` and `b` costs their weighted degrees minus the weight of `ab`. -/
theorem exists_wcost_isolate_pair (H : WeightedGraph (Fin n)) (hn : 3 ≤ n) {a b : Fin n}
    (hab : a ≠ b) : ∃ P : KPartition (Fin n) 3, wcost H P = H.cut {a} + H.cut {b} - H.w a b := by
  obtain ⟨c, hc⟩ : ({a, b}ᶜ : Finset (Fin n)).Nonempty := by
    rw [← card_pos, card_compl, card_pair hab, Fintype.card_fin]
    omega
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hc
  let P : KPartition (Fin n) 3 := ⟨fun v => if v = a then 0 else if v = b then 1 else 2, fun i => by
    fin_cases i
    · exact ⟨a, by simp⟩
    · exact ⟨b, by simp [hab.symm]⟩
    · exact ⟨c, by simp [hc]⟩⟩
  have h0 : P.part 0 = {a} := by
    ext v
    simp only [KPartition.mem_part, P, mem_singleton]
    split_ifs <;> simp_all
  have h1 : P.part 1 = {b} := by
    ext v
    simp only [KPartition.mem_part, P, mem_singleton]
    split_ifs <;> simp_all
  have h2 : P.part 2 = {a, b}ᶜ := by
    ext v
    simp only [KPartition.mem_part, P, mem_compl, mem_insert, mem_singleton]
    split_ifs <;> simp_all
  refine ⟨P, ?_⟩
  have h3 := two_mul_wcost H P
  have h4 := H.edge_eq_three_cuts hab
  rw [Fin.sum_univ_three, h0, h1, h2, H.cut_compl] at h3
  linarith

/-- **Proposition 29** (`prop:weighted-lb`). -/
theorem weighted_lb : Statement.weighted_lb := by
  intro n hn
  refine ⟨fun b T hT => ?_, ((reconstruct (V := Fin n)).map fun H => wMinKCut H 3).cast (by simp),
    fun H => by rw [DTree.eval, DTree.run_cast, DTree.run_map, reconstruct_run]⟩
  by_contra! hcon
  -- integer weights for every nonempty set of fewer than `binom(n, 2)` cuts
  have hZ (𝒬 : Finset (Finset (Fin n))) : ∃ z : Fin n → Fin n → ℤ, 𝒬.Nonempty →
      #𝒬 < n.choose 2 → (∀ u v, z u v = z v u) ∧ (∀ v, z v v = 0) ∧ (∃ a b, 0 < z a b) ∧
        ∀ S ∈ 𝒬, ∑ u ∈ S, ∑ v ∈ Sᶜ, z u v = 0 := by
    by_cases h : 𝒬.Nonempty ∧ #𝒬 < n.choose 2
    · obtain ⟨z, hz⟩ := exists_weights h.1 h.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose z hz using hZ
  -- the weight `K` exceeds all of them
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ 𝒬 u v, (z 𝒬 u v).natAbs < K := by
    let f := fun p : Finset (Finset (Fin n)) × Fin n × Fin n => (z p.1 p.2.1 p.2.2).natAbs
    exact ⟨univ.sup f + 1, fun 𝒬 u v => Nat.lt_succ_of_le (le_sup (f := f) (mem_univ (𝒬, u, v)))⟩
  have hK0 : 0 < K := (Nat.zero_le _).trans_lt (hK ∅ ⟨0, by omega⟩ ⟨0, by omega⟩)
  -- the cuts seen by the algorithm when all weights are `K`, and the degrees
  set H₀ := shifted (n := n) K 0 (fun _ _ => rfl) (fun _ _ => hK0) with hH₀
  set 𝒬 : Finset (Finset (Fin n)) :=
    ((T.transcript H₀.cut).map Prod.fst).toFinset ∪ univ.image fun v => {v} with h𝒬
  have hdeg (v) : {v} ∈ 𝒬 := mem_union_right _ (mem_image_of_mem _ (mem_univ v))
  have hcard : #𝒬 < n.choose 2 := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
      (hcon H₀ (isPositiveIntegral_shifted _ _))
    · refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map, DTree.transcript_length]
    · exact card_image_le.trans (by simp)
  obtain ⟨hsymm, hdiag, ⟨a, a', hpos⟩, hzero⟩ := hz 𝒬 ⟨_, hdeg ⟨0, by omega⟩⟩ hcard
  -- after the change `z` the algorithm sees the same answers, so its output is the same
  set H₁ := shifted K (z 𝒬) hsymm (hK 𝒬) with hH₁
  have hcut : ∀ S ∈ 𝒬, H₀.cut S = H₁.cut S := fun S hS => by
    rw [hH₀, hH₁, shifted_cut, shifted_cut, hzero S hS]
    simp
  have hrun : T.eval H₀.cut = T.eval H₁.cut := congrArg Prod.fst <|
    T.run_eq_of_agree H₀.cut H₁.cut fun S v hS => hcut S <| mem_union_left _ <|
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(S, v), hS, rfl⟩)
  rw [hT _ (isPositiveIntegral_shifted _ _), hT _ (isPositiveIntegral_shifted _ _)] at hrun
  -- but isolating the endpoints of an edge with positive change is cheaper than before
  have hne : Nonempty (KPartition (Fin n) 3) :=
    (Checks.nonempty_kPartition_iff (by norm_num)).mpr (by simpa using hn)
  have h1 : (K : ℝ) * (2 * n - 3) ≤ wMinKCut H₀ 3 := le_ciInf fun P => le_wcost_shifted _ _ P
  have haa' : a ≠ a' := fun h => by
    rw [← h, hdiag] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨P, hP⟩ := exists_wcost_isolate_pair H₁ hn haa'
  have h2 : wMinKCut H₁ 3 ≤ wcost H₁ P := ciInf_le (Set.finite_range _).bddBelow P
  have h3 : H₁.w a a' = K + z 𝒬 a a' := ite_eq_right haa'
  have h4 (v) : H₁.cut {v} = K * (n - 1) := by
    rw [← hcut _ (hdeg v), hH₀, shifted_cut]
    simp
  have h5 : (0 : ℝ) < z 𝒬 a a' := by exact_mod_cast hpos
  rw [h4, h4, h3] at hP
  rw [hrun] at h1
  linarith

end ExactKCut
