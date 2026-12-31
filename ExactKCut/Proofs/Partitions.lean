import ExactKCut.Proofs.Counting

/-!
# Two ways to make a partition

The proofs compare a partition with one that isolates chosen vertices, and with the one obtained by
moving a single vertex to another part.
-/

set_option linter.unusedSectionVars false

namespace ExactKCut

open Finset Checks
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (G : SimpleGraph V)

/-! ## Isolating a set of vertices -/

/-- The partition into the vertices of `S`, each on its own, and the rest. -/
noncomputable def isolate (S : Finset V) (hS : #S = k) (hne : Sᶜ.Nonempty) :
    KPartition V (k + 1) where
  label v := if h : v ∈ S then (S.equivFinOfCardEq hS ⟨v, h⟩).castSucc else Fin.last k
  surj i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain ⟨v, hv⟩ := hne
      exact ⟨v, dite_eq_right (mem_compl.mp hv)⟩
    · exact ⟨(S.equivFinOfCardEq hS).symm j, by simp⟩

section isolate

variable {S : Finset V} (hS : #S = k) (hne : Sᶜ.Nonempty)

theorem isolate_part_last : ((isolate S hS hne).part (Fin.last k))ᶜ = S := by
  ext v
  by_cases h : v ∈ S <;> simp [isolate, h, Fin.castSucc_ne_last]

theorem isolate_part_label {v : V} (hv : v ∈ S) :
    (isolate S hS hne).part ((isolate S hS hne).label v) = {v} := by
  ext w
  by_cases hw : w ∈ S
  · simp [isolate, hv, hw]
  · simp only [KPartition.mem_part, isolate, hv, hw, dite_true, dite_false, mem_singleton]
    exact ⟨fun h => absurd h.symm (Fin.castSucc_ne_last _), fun h => absurd (h ▸ hv) hw⟩

/-- Isolating `S` costs the total degree of `S`, minus the number of edges inside `S`. -/
theorem two_mul_cost_isolate :
    2 * cost G (isolate S hS hne) + ∑ v ∈ S, degIn G v S = 2 * ∑ v ∈ S, deg G v := by
  have h := two_mul_cost_add G (isolate S hS hne) (Fin.last k)
  rw [isolate_part_last] at h
  rw [← h, add_right_inj]
  refine sum_congr rfl fun v hv => ?_
  rw [isolate_part_label hS hne hv, ← degIn_erase G v {v}]
  simp [degIn]

include hS hne in
/-- `λ_{k+1}(G)` is at most the total degree of any `k` vertices, if there are more than `k`. -/
theorem minKCut_le_sum_deg : minKCut G (k + 1) ≤ ∑ v ∈ S, deg G v := by
  have h1 := two_mul_cost_isolate G hS hne
  have h2 := minKCut_le G (isolate S hS hne)
  omega

theorem subset_isolated_isolate : S ⊆ (isolate S hS hne).isolated := by
  intro v hv
  rw [KPartition.mem_isolated, KPartition.mem_singletons, isolate_part_label hS hne hv,
    card_singleton]

/-- The edges cut when the vertices of `S` are isolated are the edges that meet `S`. -/
theorem cost_isolate :
    cost G (isolate S hS hne) = #{e ∈ edges G | ∃ v ∈ e, v ∈ S} := by
  refine congrArg card (Finset.ext fun e => ?_)
  induction e with | _ a b
  simp only [mem_crossing, mem_filter, mem_edges, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  refine and_congr_right fun hab => ⟨fun h => ?_, ?_⟩
  · by_contra! hn
    exact h (by simp [isolate, hn.1, hn.2])
  · rintro (h | h) he
    · have hb := (KPartition.mem_part _).mpr he.symm
      rw [isolate_part_label hS hne h, mem_singleton] at hb
      exact hab.ne hb.symm
    · have ha := (KPartition.mem_part _).mpr he
      rw [isolate_part_label hS hne h, mem_singleton] at ha
      exact hab.ne ha

end isolate

/-! ## Isolated vertices -/

/-- There are as many isolated vertices as singleton parts. -/
theorem card_isolated (P : KPartition V k) : #P.isolated = #P.singletons := by
  refine card_nbij P.label (fun v hv => P.mem_isolated.mp hv) (fun v hv w _ h => ?_) fun i hi => ?_
  · obtain ⟨x, hx⟩ := card_eq_one.mp (P.mem_singletons.mp (P.mem_isolated.mp hv))
    have h1 : v ∈ P.part (P.label v) := P.mem_part.mpr rfl
    have h2 : w ∈ P.part (P.label v) := P.mem_part.mpr h.symm
    rw [hx, mem_singleton] at h1 h2
    exact h1.trans h2.symm
  · obtain ⟨v, rfl⟩ := P.surj i
    exact ⟨v, P.mem_isolated.mpr hi, rfl⟩

/-- An edge at an isolated vertex crosses the partition. -/
theorem mem_crossing_of_mem_isolated {P : KPartition V k} {e : Sym2 V} (he : e ∈ edges G) {v : V}
    (hv : v ∈ e) (hvP : v ∈ P.isolated) : e ∈ crossing G P := by
  obtain ⟨w, rfl⟩ := hv
  have hvw := mem_edges.mp he
  refine (mem_crossing G).mpr ⟨hvw, fun h => hvw.ne ?_⟩
  obtain ⟨x, hx⟩ := card_eq_one.mp (P.mem_singletons.mp (P.mem_isolated.mp hvP))
  have h1 : v ∈ P.part (P.label v) := P.mem_part.mpr rfl
  have h2 : w ∈ P.part (P.label v) := P.mem_part.mpr h.symm
  rw [hx, mem_singleton] at h1 h2
  exact h1.trans h2.symm

/-- Isolating the vertices of `S` costs at least the number of edges that meet `S`. -/
theorem card_le_cost_of_subset_isolated {P : KPartition V k} {S : Finset V} (h : S ⊆ P.isolated) :
    #{e ∈ edges G | ∃ v ∈ e, v ∈ S} ≤ cost G P :=
  card_le_card fun _ he =>
    let ⟨he, _, hv, hvS⟩ := mem_filter.mp he
    mem_crossing_of_mem_isolated G he hv (h hvS)

/-- The degrees of the isolated vertices and the edges between the other parts count each crossing
edge once, and each edge between two isolated vertices once more. -/
theorem cost_add_card_inter_sym2 (P : KPartition V k) :
    cost G P + #(edges G ∩ P.isolated.sym2) =
      ∑ v ∈ P.isolated, deg G v + #(edges G ∩ P.separatedLarge) := by
  have h : #{e ∈ edges G | ∃ v ∈ e, v ∈ P.isolated} + #(edges G ∩ P.separatedLarge) =
      cost G P := by
    rw [cost, ← card_filter_add_card_filter_not (s := crossing G P)
      fun e => ∃ v ∈ e, v ∈ P.isolated]
    congr 2
    · ext e
      simp only [mem_filter]
      exact ⟨fun ⟨he, v, hv, hvP⟩ => ⟨mem_crossing_of_mem_isolated G he hv hvP, v, hv, hvP⟩,
        fun ⟨he, h⟩ => ⟨(mem_inter.mp he).1, h⟩⟩
    · ext e
      simp only [crossing, KPartition.separatedLarge, mem_inter, mem_filter, not_exists, not_and,
        and_assoc]
  rw [sum_deg_eq]
  omega

/-- There is at most one edge inside a set of two vertices. -/
theorem card_inter_sym2_le_one {S : Finset V} (hS : #S ≤ 2) : #(edges G ∩ S.sym2) ≤ 1 := by
  refine card_le_one.mpr fun e he e' he' => ?_
  induction e with | _ a b
  induction e' with | _ a' b'
  simp only [mem_inter, mem_edges, mk_mem_sym2_iff] at he he'
  obtain ⟨hab, ha, hb⟩ := he
  obtain ⟨hab', ha', hb'⟩ := he'
  have h : ({a, b} : Finset V) = S := eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by rwa [card_pair hab.ne])
  rw [← h, mem_insert, mem_singleton] at ha' hb'
  have := hab'.ne
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all [Sym2.eq_swap]

/-- Isolating the vertices of `S` gives `|S|` singleton parts, if at least two vertices are left. -/
theorem card_singletons_isolate {S : Finset V} (hS : #S = k) (hne : Sᶜ.Nonempty) (h : 2 ≤ #Sᶜ) :
    #(isolate S hS hne).singletons = k := by
  refine (card_isolated _).symm.trans ((congrArg card ?_).trans hS)
  refine Subset.antisymm (fun v hv => ?_) (subset_isolated_isolate hS hne)
  by_contra hvS
  have hl : (isolate S hS hne).label v = Fin.last k := dite_eq_right hvS
  rw [KPartition.mem_isolated, KPartition.mem_singletons, hl, ← compl_compl
    ((isolate S hS hne).part (Fin.last k)), isolate_part_last] at hv
  omega

/-! ## Moving a vertex -/

/-- Move `u` to the part `j`. The part of `u` must have another vertex. -/
def KPartition.move (P : KPartition V k) {u : V} (hu : P.label u ∈ P.large) (j : Fin k) :
    KPartition V k where
  label := Function.update P.label u j
  surj i := by
    by_cases hi : i = P.label u
    · obtain ⟨w, hw, hwu⟩ := exists_mem_ne (one_lt_two.trans_le (P.mem_large.mp hu)) u
      exact ⟨w, by rw [Function.update_of_ne hwu, hi, ← P.mem_part]; exact hw⟩
    · obtain ⟨w, rfl⟩ := P.surj i
      exact ⟨w, Function.update_of_ne (fun h => hi (by rw [h])) _ _⟩

variable {G} {P : KPartition V k} {u : V}

/-- Moving `u` cuts its edges to the old part and joins it to its neighbours in the new part. -/
theorem cost_move (hu : P.label u ∈ P.large) {j : Fin k} (hj : j ≠ P.label u) :
    cost G (P.move hu j) + degIn G u (P.part j) =
      cost G P + degIn G u (P.part (P.label u)) := by
  have h1 := cost_add_degIn G P u
  have h2 := cost_add_degIn G (P.move hu j) u
  have h3 : (P.move hu j).part ((P.move hu j).label u) = insert u (P.part j) := by
    ext w
    by_cases hw : w = u
    · simp [hw]
    · simp [KPartition.move, hw]
  have h4 : {e ∈ crossing G (P.move hu j) | u ∉ e} = {e ∈ crossing G P | u ∉ e} := by
    ext e
    induction e with | _ a b
    simp only [mem_filter, mem_crossing, Sym2.mem_iff, not_or, KPartition.move]
    refine and_congr_left fun hab => ?_
    rw [Function.update_of_ne (Ne.symm hab.1), Function.update_of_ne (Ne.symm hab.2)]
  rw [h3, h4, ← degIn_erase G u (insert u (P.part j)), erase_insert (by simpa using hj.symm)] at h2
  omega

/-- **The effect of moving `u` out of its part.** Let `P` have `t` parts with at least two vertices,
one of them the part of `u`, and `s` singleton parts. Moving `u` to each of the other `t - 1` large
parts in turn never beats the optimum, and each singleton part holds at most one neighbour of `u`.
So the degree of `u` is at most `(t - 1) (cost P - λ_k)`, plus `t` times its number of neighbours in
its own part, plus `s`. -/
theorem deg_le_of_large (hu : P.label u ∈ P.large) :
    (deg G u : ℝ) ≤ (#P.large - 1) * (cost G P - minKCut G k) +
      #P.large * degIn G u (P.part (P.label u)) + #P.singletons := by
  set a := degIn G u (P.part (P.label u))
  have hmove (j) (hj : j ∈ P.large.erase (P.label u)) :
      minKCut G k + degIn G u (P.part j) ≤ cost G P + a := by
    rw [← cost_move hu (ne_of_mem_erase hj)]
    exact Nat.add_le_add_right (minKCut_le G _) _
  have hlarge := sum_le_sum hmove
  rw [sum_add_distrib, sum_const, sum_const, card_erase_of_mem hu, smul_eq_mul, smul_eq_mul]
    at hlarge
  have hsing : ∑ j ∈ P.singletons, degIn G u (P.part j) ≤ #P.singletons := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun j hj => (degIn_le_card G u _).trans_eq (P.mem_singletons.mp hj)
  have hdeg : deg G u = a + ∑ j ∈ P.large.erase (P.label u), degIn G u (P.part j) +
      ∑ j ∈ P.singletons, degIn G u (P.part j) := by
    rw [add_sum_erase _ (fun j => degIn G u (P.part j)) hu, ← P.compl_large, sum_add_sum_compl,
      sum_degIn_part, deg_eq_degIn]
  have ht : 1 ≤ #P.large := card_pos.mpr ⟨_, hu⟩
  have key : deg G u + (#P.large - 1) * minKCut G k ≤
      (#P.large - 1) * (cost G P + a) + a + #P.singletons := by omega
  have key' : (deg G u + (#P.large - 1) * minKCut G k : ℝ) ≤
      (#P.large - 1) * (cost G P + a) + a + #P.singletons := by
    rw [← Nat.cast_one, ← Nat.cast_sub ht]
    exact_mod_cast key
  linarith

end ExactKCut
