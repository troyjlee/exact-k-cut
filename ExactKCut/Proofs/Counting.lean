import ExactKCut.Checks

/-!
# Counting edges vertex by vertex

The definitions count unordered pairs. The proofs count neighbours instead: `degIn G v T` is the
number of neighbours of `v` in `T`. This file translates between the two, for edges between two
sets, for a set of pairs seen from one vertex, and for the cost of a partition.
-/

set_option linter.unusedSectionVars false

namespace ExactKCut

open Finset CutQueryComplexity Checks
open scoped Classical

variable {V : Type} [Fintype V] {k : ℕ}

/-! ## The parts of a partition -/

namespace KPartition

variable (P : KPartition V k)

@[simp] theorem mem_part {v : V} {i : Fin k} : v ∈ P.part i ↔ P.label v = i := by simp [part]

theorem card_part_pos (i : Fin k) : 0 < #(P.part i) := by
  obtain ⟨v, hv⟩ := P.surj i
  exact card_pos.mpr ⟨v, by simpa using hv⟩

@[simp] theorem mem_singletons {i : Fin k} : i ∈ P.singletons ↔ #(P.part i) = 1 := by
  simp [singletons]

@[simp] theorem mem_large {i : Fin k} : i ∈ P.large ↔ 2 ≤ #(P.part i) := by simp [large]

@[simp] theorem mem_isolated {v : V} : v ∈ P.isolated ↔ P.label v ∈ P.singletons := by
  simp [isolated]

theorem notMem_singletons {i : Fin k} : i ∉ P.singletons ↔ i ∈ P.large := by
  have := P.card_part_pos i
  simp only [mem_singletons, mem_large]
  omega

theorem compl_large : P.largeᶜ = P.singletons := by
  ext i
  rw [mem_compl, ← P.notMem_singletons, not_not]

theorem card_large_add_card_singletons : #P.large + #P.singletons = k := by
  rw [← P.compl_large, card_add_card_compl, Fintype.card_fin]

/-- Summing over all parts is summing over all vertices. -/
theorem sum_part {M : Type} [AddCommMonoid M] (f : Fin k → V → M) :
    ∑ i, ∑ v ∈ P.part i, f i v = ∑ v, f (P.label v) v := by
  rw [← sum_fiberwise (s := univ) (g := P.label)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hv).2]

/-- Summing over the parts other than `i` is summing over the vertices outside the part `i`. -/
theorem sum_compl_part [DecidableEq V] {M : Type} [AddCommMonoid M] (i : Fin k)
    (f : Fin k → V → M) :
    ∑ j ∈ univ.erase i, ∑ v ∈ P.part j, f j v = ∑ v ∈ (P.part i)ᶜ, f (P.label v) v := by
  rw [← sum_fiberwise_of_maps_to (s := (P.part i)ᶜ) (t := univ.erase i) (g := P.label) (by simp)]
  refine sum_congr rfl fun j hj => sum_congr ?_ fun v hv => by rw [(mem_filter.mp hv).2]
  ext v
  simp only [mem_part, mem_filter, mem_compl]
  exact ⟨fun h => ⟨h ▸ ne_of_mem_erase hj, h⟩, fun h => h.2⟩

/-- Of three parts of `V ⊕ W`, two meet `V` or two meet `W`. -/
theorem exists_split {W : Type} [Fintype W] (P : KPartition (V ⊕ W) 3) :
    (∃ x y, P.label (.inl x) ≠ P.label (.inl y)) ∨
      ∃ r s, P.label (.inr r) ≠ P.label (.inr s) := by
  by_contra! h
  obtain ⟨a, ha⟩ := P.surj 0
  obtain ⟨b, hb⟩ := P.surj 1
  obtain ⟨c, hc⟩ := P.surj 2
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> grind

/-- The parts cut any set into disjoint pieces. -/
theorem sum_card_inter_part [DecidableEq V] (R : Finset V) : ∑ i, #(R ∩ P.part i) = #R := by
  rw [card_eq_sum_card_fiberwise (f := P.label) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)]
  refine sum_congr rfl fun i _ => congrArg card ?_
  ext v
  simp

end KPartition

variable [DecidableEq V] (G : SimpleGraph V)

/-! ## Neighbours in a set -/

/-- The number of neighbours of `v` in `T`: the paper's `e_G({v}, T)`. -/
noncomputable def degIn (v : V) (T : Finset V) : ℕ := #{w ∈ T | G.Adj v w}

theorem degIn_le_card (v : V) (T : Finset V) : degIn G v T ≤ #T := card_filter_le _ _

/-- A vertex is not its own neighbour. -/
theorem degIn_erase (v : V) (T : Finset V) : degIn G v (T.erase v) = degIn G v T := by
  refine congrArg card ?_
  ext w
  simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩

theorem degIn_union (v : V) {S T : Finset V} (h : Disjoint S T) :
    degIn G v (S ∪ T) = degIn G v S + degIn G v T := by
  rw [degIn, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rfl

theorem sum_degIn_part (P : KPartition V k) (v : V) :
    ∑ i, degIn G v (P.part i) = degIn G v univ := by
  rw [degIn, ← P.sum_card_inter_part]
  refine sum_congr rfl fun i _ => congrArg card ?_
  ext w
  simp [and_comm]

/-- The adjacent pairs in `S × T`, counted from either side. -/
theorem sum_degIn_comm (S T : Finset V) : ∑ v ∈ S, degIn G v T = ∑ w ∈ T, degIn G w S := by
  simp only [degIn, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  rw [G.adj_comm]

/-- For disjoint sets, `|E_G(S, T)|` is the number of neighbours in `T`, summed over `S`. -/
theorem card_between {S T : Finset V} (h : Disjoint S T) :
    #(between G S T) = ∑ v ∈ S, degIn G v T := by
  have h' : between G S T = {p ∈ S ×ˢ T | G.Adj p.1 p.2}.image fun p => s(p.1, p.2) := by
    ext e
    simp only [between, mem_filter, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨he, x, hx, y, hy, rfl⟩
      exact ⟨x, y, ⟨⟨hx, hy⟩, mem_edges.mp he⟩, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
      exact ⟨mem_edges.mpr hxy, x, hx, y, hy, rfl⟩
  rw [h', card_image_of_injOn]
  · simp only [degIn, card_filter, sum_product]
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp hq
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hq.1.2 (disjoint_left.mp h hp.1.1)

theorem cutSize_eq_sum (S : Finset V) : cutSize G S = ∑ v ∈ S, degIn G v Sᶜ :=
  card_between G disjoint_compl_right

theorem cutSize_compl (S : Finset V) : cutSize G Sᶜ = cutSize G S := by
  rw [cutSize_eq_sum, cutSize_eq_sum, compl_compl, sum_degIn_comm]

variable {G} in
/-- The answers for two graphs without common edges add up. -/
theorem cutSize_sup {H : SimpleGraph V} (h : Disjoint G H) (S : Finset V) :
    cutSize (G ⊔ H) S = cutSize G S + cutSize H S := by
  simp only [cutSize_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [degIn, SimpleGraph.sup_adj, filter_or]
  refine card_union_of_disjoint (disjoint_filter.mpr fun w _ h1 h2 => ?_)
  exact (disjoint_iff_inf_le.mp h) ⟨h1, h2⟩

theorem mem_between {S T : Finset V} {u v : V} :
    s(u, v) ∈ between G S T ↔ G.Adj u v ∧ (u ∈ S ∧ v ∈ T ∨ v ∈ S ∧ u ∈ T) := by
  simp only [between, mem_filter, mem_edges]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hx, hy⟩
    · exact .inr ⟨hx, hy⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- Along an embedding, a cut query is answered by the graph that is embedded. -/
theorem cutSize_map {U : Type} [Fintype U] [DecidableEq U] (φ : U ↪ V) (H : SimpleGraph U)
    (S : Finset V) : cutSize (H.map φ) S = cutSize H {u | φ u ∈ S} := by
  set S' : Finset U := {u | φ u ∈ S} with hS'
  have h : between (H.map φ) S Sᶜ = (between H S' S'ᶜ).map φ.sym2Map := by
    refine Subset.antisymm (fun e he => ?_) fun e he => ?_
    · induction e with | _ a b
      obtain ⟨hab, h⟩ := (mem_between _).mp he
      obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj φ H a b).mp hab
      exact mem_map.mpr ⟨s(u, v), (mem_between H).mpr ⟨huv, by simpa [hS'] using h⟩, rfl⟩
    · obtain ⟨e', he', rfl⟩ := mem_map.mp he
      induction e' with | _ u v
      obtain ⟨huv, h⟩ := (mem_between H).mp he'
      exact (mem_between _).mpr
        ⟨(SimpleGraph.map_adj φ H _ _).mpr ⟨u, v, huv, rfl, rfl⟩, by simpa [hS'] using h⟩
  rw [cutSize, h, card_map, cutSize]

@[simp] theorem edges_bot : edges (⊥ : SimpleGraph V) = ∅ := by simp [edges]

variable {G} in
/-- **Splitting a clique.** Let `φ` embed `α` in `V` such that `φ u` and `φ v` are adjacent for all
`u ≠ v`, except for the edges `uv` of a graph `F`. If a set contains some of the vertices `φ u` but
not all, then at least `|α| - 1 - |E(F)|` edges leave it. -/
theorem card_le_cutSize_add {α : Type} [Fintype α] [DecidableEq α] (φ : α ↪ V) (F : SimpleGraph α)
    (hφ : ∀ u v, u ≠ v → ¬F.Adj u v → G.Adj (φ u) (φ v)) {S : Finset V} {u v : α} (hu : φ u ∈ S)
    (hv : φ v ∉ S) : Fintype.card α ≤ cutSize G S + #(edges F) + 1 := by
  -- one separated pair for each vertex other than `u`
  set f : α → Sym2 α := fun w => if φ w ∈ S then s(v, w) else s(u, w) with hf
  have hinj : Set.InjOn f (univ.erase u : Finset α) := fun w hw w' hw' h => by
    have hw : w ≠ u := ne_of_mem_erase hw
    have hw' : w' ≠ u := ne_of_mem_erase hw'
    simp only [hf] at h
    split_ifs at h <;> simp only [Sym2.eq_iff] at h <;> grind
  have h1 : ((univ.erase u).image f \ edges F).map φ.sym2Map ⊆ between G S Sᶜ := fun e he => by
    obtain ⟨e', he', rfl⟩ := mem_map.mp he
    obtain ⟨h2, h3⟩ := mem_sdiff.mp he'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h2
    have hw : w ≠ u := ne_of_mem_erase hw
    simp only [hf] at h3 ⊢
    split_ifs at h3 ⊢ with hwS
    · exact (mem_between G).mpr ⟨hφ v w (fun h => hv (h ▸ hwS)) (by simpa using h3),
        .inr ⟨hwS, mem_compl.mpr hv⟩⟩
    · exact (mem_between G).mpr ⟨hφ u w hw.symm (by simpa using h3), .inl ⟨hu, mem_compl.mpr hwS⟩⟩
  have h2 := card_le_card h1
  have h3 := card_le_card_sdiff_add_card (s := (univ.erase u).image f) (t := edges F)
  rw [card_image_of_injOn hinj, card_erase_of_mem (mem_univ u), card_univ] at h3
  rw [card_map] at h2
  rw [cutSize]
  omega

theorem deg_eq_degIn (v : V) : deg G v = degIn G v univ := by
  rw [deg, cutSize_eq_sum, sum_singleton, ← degIn_erase G v univ, erase_eq, compl_eq_univ_sdiff]

theorem degIn_add_degIn_compl (v : V) (T : Finset V) :
    degIn G v T + degIn G v Tᶜ = deg G v := by
  rw [← degIn_union G v disjoint_compl_right, union_compl, deg_eq_degIn]

/-- Each edge inside `S` is counted twice by the degrees in `S`, each edge leaving `S` once. -/
theorem cutSize_add_sum_degIn (S : Finset V) :
    cutSize G S + ∑ v ∈ S, degIn G v S = ∑ v ∈ S, deg G v := by
  rw [cutSize_eq_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by rw [add_comm, degIn_add_degIn_compl]

theorem deg_lt_card (v : V) : deg G v < Fintype.card V := by
  rw [deg_eq_degree]
  exact G.degree_lt_card_verts v

theorem sum_deg_union_le (S T : Finset V) :
    ∑ v ∈ S ∪ T, deg G v ≤ ∑ v ∈ S, deg G v + ∑ v ∈ T, deg G v :=
  (Nat.le_add_right _ _).trans_eq sum_union_inter

/-! ## Sets of pairs seen from a vertex -/

/-- The pairs of `F` at `u` correspond to their other endpoints. -/
theorem card_filter_mem (F : Finset (Sym2 V)) (u : V) :
    #{e ∈ F | u ∈ e} = #{w | s(u, w) ∈ F} := by
  have h : {e ∈ F | u ∈ e} = ({w | s(u, w) ∈ F} : Finset V).image fun w => s(u, w) := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨he, w, rfl⟩
      exact ⟨w, he, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, Sym2.mem_mk_left u w⟩
  rw [h, card_image_of_injective _ fun _ _ => Sym2.congr_right.mp]

theorem card_edges_filter_mem (v : V) : #{e ∈ edges G | v ∈ e} = deg G v := by
  rw [card_filter_mem, deg_eq_degIn, degIn]
  simp

/-- A pair has at most two endpoints, so the degrees in `F` add up to at most `2 |F|`. -/
theorem sum_card_filter_mem_le (F : Finset (Sym2 V)) : ∑ v, #{e ∈ F | v ∈ e} ≤ 2 * #F := by
  simp only [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun e _ => ?_
  induction e with | _ a b
  rw [← card_filter]
  refine (card_le_card fun v hv => ?_).trans (card_le_two (a := a) (b := b))
  simpa using hv

/-- The degrees in `Z` count each edge that meets `Z` once, and each edge inside `Z` once more. -/
theorem sum_deg_eq (Z : Finset V) :
    ∑ v ∈ Z, deg G v = #{e ∈ edges G | ∃ v ∈ e, v ∈ Z} + #(edges G ∩ Z.sym2) := by
  have h (e) (he : e ∈ edges G) : ∑ v ∈ Z, (if v ∈ e then 1 else 0) =
      (if ∃ v ∈ e, v ∈ Z then 1 else 0) + if e ∈ Z.sym2 then 1 else 0 := by
    induction e with | _ a b
    have hab : a ≠ b := (mem_edges.mp he).ne
    simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, mk_mem_sym2_iff]
    rw [sum_congr rfl fun v _ => show (if v = a ∨ v = b then 1 else 0) =
      (if v = a then 1 else 0) + if v = b then 1 else 0 by split_ifs <;> simp_all]
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z <;> simp [ha, hb]
  simp only [← card_edges_filter_mem, card_filter]
  rw [sum_comm, sum_congr rfl h, sum_add_distrib, ← card_filter, ← card_filter,
    filter_mem_eq_inter]

/-- The degrees add up to twice the number of edges. -/
theorem sum_deg : ∑ v, deg G v = 2 * #(edges G) := by
  rw [sum_deg_eq, two_mul, sym2_univ, inter_univ, Nat.add_right_cancel_iff]
  congr 1
  ext e
  induction e with | _ a b
  simp

/-- The edges that meet `Z` number at most the total degree of `Z`. -/
theorem card_edges_filter_exists_mem_le (Z : Finset V) :
    #{e ∈ edges G | ∃ v ∈ e, v ∈ Z} ≤ ∑ v ∈ Z, deg G v :=
  (Nat.le_add_right _ _).trans_eq (sum_deg_eq G Z).symm

/-! ## The cost of a partition -/

@[simp] theorem mem_crossing {P : KPartition V k} {u v : V} :
    s(u, v) ∈ crossing G P ↔ G.Adj u v ∧ P.label u ≠ P.label v := by
  simp [crossing]

/-- `2 cost_H(P) = ∑ᵢ q_H(Pᵢ)` for weighted graphs. -/
theorem two_mul_wcost (H : WeightedGraph V) (P : KPartition V k) :
    2 * wcost H P = ∑ i, H.cut (P.part i) := by
  simp only [WeightedGraph.cut]
  rw [P.sum_part fun i u => ∑ v ∈ (P.part i)ᶜ, H.w u v, wcost, mul_div_cancel₀ _ two_ne_zero]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_ite, sum_const_zero, zero_add]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp [eq_comm]

/-- `2 cost_G(P) = ∑ᵢ q_G(Pᵢ)`. -/
theorem two_mul_cost (P : KPartition V k) : 2 * cost G P = ∑ i, cutSize G (P.part i) := by
  have h := two_mul_wcost (SimpleGraph.toWeighted G) P
  simp only [← cost_eq_wcost, ← cutSize_eq_cut] at h
  exact_mod_cast h

/-- The edges cut by `P`, counted at both endpoints. -/
theorem two_mul_cost_eq_sum (P : KPartition V k) :
    2 * cost G P = ∑ v, degIn G v (P.part (P.label v))ᶜ := by
  rw [two_mul_cost, ← P.sum_part fun i v => degIn G v (P.part i)ᶜ]
  exact sum_congr rfl fun i _ => cutSize_eq_sum G _

/-- `P` cuts every edge that leaves one of its parts. -/
theorem cutSize_part_le_cost (P : KPartition V k) (i : Fin k) :
    cutSize G (P.part i) ≤ cost G P := by
  refine card_le_card fun e he => ?_
  obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_filter.mp he
  rw [mem_crossing]
  refine ⟨mem_edges.mp he, fun h => ?_⟩
  simp only [mem_compl, KPartition.mem_part] at hx hy
  exact hy (h ▸ hx)

/-- The edges cut by `P` are those away from `u` and those from `u` to the other parts. -/
theorem cost_add_degIn (P : KPartition V k) (u : V) :
    cost G P + degIn G u (P.part (P.label u)) = #{e ∈ crossing G P | u ∉ e} + deg G u := by
  have h : #{e ∈ crossing G P | u ∈ e} = degIn G u (P.part (P.label u))ᶜ := by
    rw [card_filter_mem, degIn]
    refine congrArg card ?_
    ext w
    simp [and_comm, eq_comm]
  rw [cost, ← card_filter_add_card_filter_not fun e => u ∈ e, h,
    ← degIn_add_degIn_compl G u (P.part (P.label u))]
  omega

/-- The cost of `P` from the degrees of the vertices `R` outside the part `i`. Their total degree
counts an edge between `R` and the part `i` once and an edge inside `R` twice, so
`cost P = ∑_{v ∈ R} d(v) - e(R) - ∑_{j ≠ i} e(P_j)`. Here this is written without subtraction, with
every edge counted at both endpoints. -/
theorem two_mul_cost_add (P : KPartition V k) (i : Fin k) :
    2 * cost G P + ∑ v ∈ (P.part i)ᶜ, (degIn G v (P.part (P.label v)) + degIn G v (P.part i)ᶜ) =
      2 * ∑ v ∈ (P.part i)ᶜ, deg G v := by
  have h : ∑ v ∈ P.part i, degIn G v (P.part (P.label v))ᶜ =
      ∑ v ∈ (P.part i)ᶜ, degIn G v (P.part i) := by
    rw [← sum_degIn_comm]
    exact sum_congr rfl fun v hv => by rw [(P.mem_part).mp hv]
  rw [two_mul_cost_eq_sum, ← sum_add_sum_compl (P.part i), h, add_assoc, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h1 := degIn_add_degIn_compl G v (P.part (P.label v))
  have h2 := degIn_add_degIn_compl G v (P.part i)
  omega

theorem minKCut_le (P : KPartition V k) : minKCut G k ≤ cost G P :=
  ciInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ P

/-- The minimum is attained as soon as there is a `k`-partition. -/
theorem exists_isMinKCut [Nonempty (KPartition V k)] :
    ∃ P : KPartition V k, IsMinKCut G P ∧ cost G P = minKCut G k := by
  obtain ⟨P, hP⟩ := Finite.exists_min (cost G (k := k))
  exact ⟨P, hP, (isMinKCut_iff G P).mp hP⟩

end ExactKCut
