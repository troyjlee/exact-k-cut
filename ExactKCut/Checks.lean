import ExactKCut.AtMostTwoSingletons
import ExactKCut.FourOrMore
import ExactKCut.Quantum
import ExactKCut.Weighted
import CutQueryComplexity.Graph.Capacity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Checks of the definitions

Short proved facts that would fail if a definition did not mean what the paper means. They are not
results of the paper.
-/

set_option linter.unusedSectionVars false

namespace ExactKCut.Checks

open Finset CutQueryComplexity
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

@[simp] theorem mem_edges {G : SimpleGraph V} {u v : V} : s(u, v) ∈ edges G ↔ G.Adj u v := by
  simp [edges]

@[simp] theorem mem_separated {P : KPartition V k} {u v : V} :
    s(u, v) ∈ P.separated ↔ P.label u ≠ P.label v := by
  simp [KPartition.separated]

/-! ## The oracle and the objective -/

/-- The cut oracle is that of `CutQueryComplexity`, for unit weights. -/
theorem cutSize_eq_cut (G : SimpleGraph V) (S : Finset V) :
    (cutSize G S : ℝ) = (SimpleGraph.toWeighted G).cut S := by
  have h : between G S Sᶜ = {p ∈ S ×ˢ Sᶜ | G.Adj p.1 p.2}.image fun p => s(p.1, p.2) := by
    ext e
    induction e with | _ a b
    simp only [between, mem_filter, mem_edges, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨hab, x, hx, y, hy, he⟩
      refine ⟨x, y, ⟨⟨hx, hy⟩, ?_⟩, he.symm⟩
      rw [← mem_edges, ← he, mem_edges]
      exact hab
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, he⟩
      refine ⟨?_, x, hx, y, hy, he.symm⟩
      rw [← mem_edges, ← he, mem_edges]
      exact hxy
  rw [cutSize, h, card_image_of_injOn, WeightedGraph.cut, ← sum_product']
  · simp
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    simp only [coe_filter, mem_product, mem_compl, Set.mem_ofPred_eq] at hp hq
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp.1.1 hq.1.2

/-- `deg` is the degree. -/
theorem deg_eq_degree (G : SimpleGraph V) (v : V) : deg G v = G.degree v := by
  have h := cutSize_eq_cut G {v}
  rw [WeightedGraph.cut_singleton, WeightedGraph.degree] at h
  have : (deg G v : ℝ) = G.degree v := by
    rw [deg, h, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    simp
  exact_mod_cast this

/-- The cost of a partition is its weighted cost, for unit weights. -/
theorem cost_eq_wcost (G : SimpleGraph V) (P : KPartition V k) :
    (cost G P : ℝ) = wcost (SimpleGraph.toWeighted G) P := by
  let A : Finset (V × V) := {p | G.Adj p.1 p.2 ∧ P.label p.1 ≠ P.label p.2}
  have h : #A = cost G P * 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2)) (t := crossing G P),
      cost, ← smul_eq_mul, ← sum_const]
    · refine sum_congr rfl fun e he => ?_
      induction e with | _ a b
      have hab : G.Adj a b ∧ P.label a ≠ P.label b := by simpa [crossing] using he
      have : {p ∈ A | s(p.1, p.2) = s(a, b)} = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [A, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · exact fun h => h.2
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hab.1.symm, hab.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [this, card_pair]
      simpa using fun h => absurd h hab.1.ne
    · intro p hp
      simpa [crossing, A] using hp
  have h' : ∑ u, ∑ v, (if P.label u = P.label v then 0 else (SimpleGraph.toWeighted G).w u v) =
      (#A : ℝ) := by
    rw [← sum_product', card_filter]
    push_cast
    refine sum_congr (by simp) fun p _ => ?_
    by_cases h1 : P.label p.1 = P.label p.2 <;> by_cases h2 : G.Adj p.1 p.2 <;> simp [h1, h2]
  rw [wcost, h', h]
  push_cast
  ring

/-- `nthDeg d j` is the `j`-th smallest entry of `d`: fewer than `j` entries are below it, and at
least `j` entries are at most it. -/
theorem nthDeg_spec (d : V → ℕ) {j : ℕ} (h₁ : 1 ≤ j) (hj : j ≤ Fintype.card V) :
    #{v | d v < nthDeg d j} < j ∧ j ≤ #{v | d v ≤ nthDeg d j} := by
  set l := Multiset.sort (univ.val.map d) with hl
  have hlen : l.length = Fintype.card V := by simp [hl]
  have hcount (p : ℕ → Prop) [DecidablePred p] : #{v | p (d v)} = l.countP (fun x => p x) := by
    rw [← Multiset.coe_countP, hl, Multiset.sort_eq, Multiset.countP_map]
    rfl
  have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hj' : j - 1 < l.length := by omega
  have hx : nthDeg d j = l[j - 1] := by
    simp [nthDeg, ← hl, List.getD, hj']
  rw [hcount (· < nthDeg d j), hcount (· ≤ nthDeg d j)]
  generalize nthDeg d j = t at hx
  constructor
  · have hdrop : (l.drop (j - 1)).countP (fun x => x < t) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_drop, hx]
      simp only [decide_eq_true_eq, not_lt]
      exact hsort.rel_get_of_le (a := ⟨j - 1, hj'⟩) (b := ⟨j - 1 + i, by simp at hi; omega⟩)
        (by simp)
    have h := List.countP_append (p := fun x => decide (x < t)) (l₁ := l.take (j - 1))
      (l₂ := l.drop (j - 1))
    rw [List.take_append_drop, hdrop, add_zero] at h
    have h' := List.countP_le_length (p := fun x => decide (x < t)) (l := l.take (j - 1))
    rw [List.length_take] at h'
    omega
  · have htake : (l.take j).countP (fun x => x ≤ t) = (l.take j).length := by
      rw [List.countP_eq_length]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_take, hx]
      simp only [decide_eq_true_eq]
      exact hsort.rel_get_of_le (a := ⟨i, by simp at hi; omega⟩) (b := ⟨j - 1, hj'⟩)
        (by simp at hi ⊢; omega)
    have h := (List.take_sublist j l).countP_le (p := fun x => decide (x ≤ t))
    rw [htake, List.length_take] at h
    omega

/-- The paper's `|W| ≤ 1`. -/
theorem card_lowVerts_le_one (G : SimpleGraph V) (h : 2 ≤ Fintype.card V) :
    #(lowVerts G) ≤ 1 :=
  Nat.le_of_lt_succ (nthDeg_spec (deg G) (by norm_num) h).1

/-! ## Partitions and minima -/

/-- There is a `k`-partition exactly when `k ≤ n`, the paper's standing assumption. -/
theorem nonempty_kPartition_iff (hk : 1 ≤ k) :
    Nonempty (KPartition V k) ↔ k ≤ Fintype.card V := by
  constructor
  · rintro ⟨P⟩
    simpa using Fintype.card_le_of_surjective _ P.surj
  · intro h
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨f⟩ : Nonempty (Fin k ↪ V) := Function.Embedding.nonempty_of_card_le (by simpa using h)
    exact ⟨⟨Function.invFun f, Function.invFun_surjective f.injective⟩⟩

/-- A partition is optimal exactly when its cost is `λ_k(G)`. -/
theorem isMinKCut_iff (G : SimpleGraph V) (P : KPartition V k) :
    IsMinKCut G P ↔ cost G P = minKCut G k := by
  have : Nonempty (KPartition V k) := ⟨P⟩
  constructor
  · intro h
    exact le_antisymm (le_ciInf h) (ciInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ P)
  · intro h Q
    rw [h]
    exact ciInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ Q

/-- A complete answer exists as soon as there is a `k`-partition. -/
theorem exists_isAnswer (G : SimpleGraph V) (hk : 1 ≤ k) (h : k ≤ Fintype.card V) :
    ∃ o : KPartition V k × ℕ, IsAnswer G o := by
  have := (nonempty_kPartition_iff (V := V) hk).mpr h
  obtain ⟨P, hP⟩ := Finite.exists_min (cost G (k := k))
  exact ⟨(P, minKCut G k), hP, rfl⟩

/-- The cost of a 2-partition is the cut value of either shore, so `λ₂` is the global minimum
cut. -/
theorem cost_two (G : SimpleGraph V) (P : KPartition V 2) (i : Fin 2) :
    cost G P = cutSize G (P.part i) := by
  rw [cost, cutSize]
  congr 1
  ext e
  induction e with | _ a b
  simp only [crossing, between, mem_inter, mem_filter, mem_edges, mem_separated, mem_compl,
    KPartition.part, mem_univ, true_and]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · by_cases ha : P.label a = i
    · exact ⟨a, ha, b, fun hb => h (ha.trans hb.symm), rfl⟩
    · exact ⟨b, by omega, a, ha, Sym2.eq_swap⟩
  · rintro ⟨x, hx, y, hy, he⟩ hab
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy (hab ▸ hx)
    · exact hy (hab ▸ hx)

/-! ## Atoms and Algorithm 1 -/

/-- A pair is in the mask exactly when its endpoints lie in different atoms. -/
theorem mem_mask_iff (𝒦 : Finset (KPartition V k)) (u v : V) :
    s(u, v) ∈ mask 𝒦 ↔ v ∉ atom 𝒦 u := by
  simp [mask, atom, eq_comm]

/-- Algorithm 1 always stops with some selection. -/
theorem exists_isSelection (ℱ : Finset (KPartition V k)) (rel : KPartition V k → Finset (Fin k))
    (q : ℝ) : ∃ 𝒦, IsSelection ℱ rel q 𝒦 := by
  obtain ⟨𝒦, h𝒦, hmax⟩ := Finset.exists_max_image
    ({𝒦 | Selects ℱ rel q 𝒦} : Finset (Finset (KPartition V k))) card
    ⟨∅, by simpa using Selects.start⟩
  rw [mem_filter_univ] at h𝒦
  refine ⟨𝒦, h𝒦, fun P hP hs => ?_⟩
  have := hmax (insert P 𝒦) (by simpa using Selects.step h𝒦 hP hs)
  rw [card_insert_of_notMem (mem_sdiff.mp hP).2] at this
  omega

/-! ## Inputs exist -/

/-- Every simple graph has adjacency arrays, with its own degree sequence. -/
theorem exists_arrayInput {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ I : ArrayInput n (deg G), I.graph = G := by
  have h (v : Fin n) : Nonempty (Fin (deg G v) ≃ G.neighborFinset v) :=
    ⟨(Finset.equivFinOfCardEq (by rw [G.card_neighborFinset_eq_degree, deg_eq_degree])).symm⟩
  let f (v : Fin n) : Fin (deg G v) ≃ G.neighborFinset v := (h v).some
  refine ⟨⟨G, fun v i => f v i, fun v => Subtype.val_injective.comp (f v).injective, ?_⟩, rfl⟩
  intro v u
  constructor
  · intro hvu
    exact ⟨(f v).symm ⟨u, by simpa using hvu⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (G.mem_neighborFinset v _).mp (f v i).2

/-- In an array input, `d` is the degree sequence of the graph. -/
theorem deg_graph {n : ℕ} {d : Fin n → ℕ} (I : ArrayInput n d) : deg I.graph = d := by
  funext v
  have h : I.graph.neighborFinset v = univ.image (I.nbr v) := by
    ext u
    simp [I.adj_iff]
  rw [deg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, h,
    card_image_of_injective _ (I.nbr_injective v), card_univ, Fintype.card_fin]

/-- Li's gadget exists for every base graph, as soon as `M ≥ k² p`. -/
theorem exists_isLiGadget {p M : ℕ} (hk : 1 ≤ k) (hM : k ^ 2 * p ≤ M) (F : SimpleGraph (Fin p)) :
    ∃ L : SimpleGraph (Fin p ⊕ Fin M), IsLiGadget k F L := by
  let L : SimpleGraph (Fin p ⊕ Fin M) := SimpleGraph.fromRel fun
    | .inl u, .inl v => F.Adj u v
    | .inr _, .inr _ => True
    | .inl v, .inr w => (w : ℕ) < p - deg F v
    | _, _ => False
  refine ⟨L, by simpa using hM, fun u v => ?_, fun u v => ?_, fun v => ?_⟩
  · simp only [L, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq, F.adj_comm v u, or_self]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  · simp [L]
  · have hdeg : deg F v ≤ p := by
      rw [deg_eq_degree]
      simpa using (F.degree_lt_card_verts v).le
    have hpM : p ≤ M := le_trans (Nat.le_mul_of_pos_left p (by positivity)) hM
    have (_ : DecidablePred fun w : Fin M => L.Adj (.inl v) (.inr w)) :
        #{w : Fin M | L.Adj (.inl v) (.inr w)} = p - deg F v := by
      simp only [L, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq, not_false_eq_true, or_false,
        true_and]
      rw [Fin.card_filter_val_lt]
      omega
    rw [this, Fintype.card_fin]
    omega

/-- The edges of `Γ_t(x, y)` between the three vertex classes. -/
theorem triangleGraph_adj {t : ℕ} (x y : Finset (Fin t × Fin t)) (i i' j j' : Fin t) :
    ((triangleGraph t x y).Adj (.inl i) (.inr (.inr i')) ↔ i = i') ∧
    ((triangleGraph t x y).Adj (.inl i) (.inr (.inl j)) ↔ (i, j) ∈ x) ∧
    ((triangleGraph t x y).Adj (.inr (.inl j)) (.inr (.inr i)) ↔ (i, j) ∈ y) ∧
    ¬ (triangleGraph t x y).Adj (.inl i) (.inl i') ∧
    ¬ (triangleGraph t x y).Adj (.inr (.inl j)) (.inr (.inl j')) ∧
    ¬ (triangleGraph t x y).Adj (.inr (.inr i)) (.inr (.inr i')) := by
  simp [triangleGraph]

/-! ## The statements fit together -/

/-- Theorem 5 and the relative form of Theorem 1 give Theorem 1. -/
theorem min3_of_relative (h₅ : Statement.rsw_sparsifier) (h : Statement.min3_relative) :
    Statement.min3 := by
  intro c hc
  obtain ⟨C, a, hC⟩ := h₅ c hc
  obtain ⟨C', hC'⟩ := h
  refine ⟨|C| * 65536 + |C'|, a + 1, fun n hn => ?_⟩
  obtain ⟨q, hq, T, hT⟩ := hC n γ (by omega) (by norm_num [γ]) (by norm_num [γ])
  obtain ⟨q', hq', hsol⟩ := hC' n hn q _ ⟨T, fun G => (hT G).trans (by
    refine ENNReal.toReal_mono ?_ (MeasureTheory.OuterMeasure.mono _ fun o ho => ho.1)
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun o => Set.indicator_le_self _ _ o).trans (PMF.tsum_coe _).le)⟩
  refine ⟨q', hq'.trans ?_, hsol⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h1 : Real.log n ^ a ≤ Real.log n ^ (a + 1) := pow_le_pow_right₀ hlog (by omega)
  have h2 : Real.log n ≤ Real.log n ^ (a + 1) := by
    simpa using pow_le_pow_right₀ hlog (show 1 ≤ a + 1 by omega)
  have h3 : (q : ℝ) ≤ |C| * 65536 * n * Real.log n ^ (a + 1) := by
    calc (q : ℝ) ≤ C * (n / γ ^ 2) * Real.log n ^ a := hq
      _ = C * (65536 * n * Real.log n ^ a) := by rw [γ]; ring
      _ ≤ |C| * (65536 * n * Real.log n ^ a) := by
          gcongr
          exact le_abs_self C
      _ ≤ |C| * (65536 * n * Real.log n ^ (a + 1)) := by gcongr
      _ = _ := by ring
  have h4 : C' * n * Real.log n ≤ |C'| * n * Real.log n ^ (a + 1) := by
    calc C' * n * Real.log n ≤ |C'| * n * Real.log n := by
          gcongr
          exact le_abs_self C'
      _ ≤ _ := by gcongr
  calc (q : ℝ) + C' * n * Real.log n
      ≤ |C| * 65536 * n * Real.log n ^ (a + 1) + |C'| * n * Real.log n ^ (a + 1) := add_le_add h3 h4
    _ = _ := by ring

/-- Theorem 3 is the reconstruction upper bound together with Lemma 27. -/
theorem main_lb_iff : Statement.main_lb ↔
    (∀ k, 4 ≤ k → NearQuadraticUpper k fun _ => AllGraphs) ∧ Statement.kge4_lb :=
  ⟨fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩, fun h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩

end ExactKCut.Checks
