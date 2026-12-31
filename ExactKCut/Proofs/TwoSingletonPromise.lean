import ExactKCut.Proofs.MinThreeCut

/-!
# Theorem 18: fixed `k`, when some optimum has at most two singleton parts

The covering argument with `α = 1/(16k)`, on the candidates with at most two singleton parts. For
every candidate it gives a base value: its cost, plus one if two isolated vertices are adjacent.
Base values are integers, so such an edge matters only for the candidates of least base value, and
one search decides whether any of them has one.

As in Theorem 1, the sparsifier is found first, even if `d_{k-1} ≤ 2k`, when it is not needed.
-/

namespace ExactKCut

open Finset CutQueryComplexity Checks
open scoped Classical

section

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {H : WeightedGraph V}

/-- Isolating `k - 1` vertices of least degree shows `λ_k(G) ≤ (k - 1) d_{k-1}`, if
`2 ≤ k ≤ n`. -/
theorem minKCut_le_mul_nthDeg (G : SimpleGraph V) (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    minKCut G k ≤ (k - 1) * nthDeg (deg G) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, h⟩ := nthDeg_spec (deg G) (j := m) (by omega) (by omega)
  obtain ⟨S, hS, hSm⟩ := exists_subset_card_eq h
  have hne : Sᶜ.Nonempty := by
    rw [← card_pos, card_compl, hSm]
    omega
  refine (minKCut_le_sum_deg G hSm hne).trans ((sum_le_card_nsmul S _
    (nthDeg (deg G) m) fun v hv => (mem_filter.mp (hS hv)).2).trans_eq ?_)
  rw [hSm, smul_eq_mul, Nat.add_sub_cancel]

/-! ## The candidates -/

/-- The accuracy of the sparsifier, `1/(256 k²)`. -/
noncomputable def promiseγ (k : ℕ) : ℝ := 1 / (256 * k ^ 2)

theorem promiseγ_pos (hk : 3 ≤ k) : 0 < promiseγ k := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [promiseγ]
  positivity

theorem promiseγ_le (hk : 3 ≤ k) : promiseγ k ≤ 1 / 256 := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [promiseγ]
  gcongr
  nlinarith

/-- The candidates of `H` with at most two singleton parts. -/
noncomputable def fewSingletons (H : WeightedGraph V) (k : ℕ) : Finset (KPartition V k) :=
  {P ∈ candidateFamily H k ((1 + promiseγ k) / (1 - promiseγ k)) | #P.singletons ≤ 2}

/-- Let `k ≥ 3`. If `H` is a sparsifier of accuracy `1/(256 k²)`, `D > 0` and `λ_k(G) ≤ (k - 1) D`,
then a candidate costs less than `λ_k(G) + D/(16k)`. -/
theorem cost_lt_of_mem_fewSingletons (hk : 3 ≤ k) (hH : IsSparsifier (promiseγ k) G H)
    {P : KPartition V k} (hP : P ∈ fewSingletons H k) {D : ℝ} (hD : 0 < D)
    (hopt : (minKCut G k : ℝ) ≤ (k - 1) * D) :
    (cost G P : ℝ) < minKCut G k + D / (16 * k) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 := promiseγ_pos hk
  have h1 := promiseγ_le hk
  have h2 := hH.cost_le h0.le (by linarith) (mem_filter.mp hP).1
  have h3 : ((1 + promiseγ k) / (1 - promiseγ k)) ^ 2 ≤ 1 + 16 * promiseγ k := by
    rw [div_pow, div_le_iff₀ (by nlinarith)]
    nlinarith [pow_pos h0 3]
  have h4 : 16 * promiseγ k = 1 / (16 * k ^ 2) := by
    rw [promiseγ]
    field_simp
    norm_num
  calc (cost G P : ℝ) ≤ (1 + 16 * promiseγ k) * minKCut G k := h2.trans (by gcongr)
    _ = minKCut G k + minKCut G k / (16 * k ^ 2) := by
      rw [h4]
      ring
    _ ≤ minKCut G k + (k - 1) * D / (16 * k ^ 2) := by gcongr
    _ < minKCut G k + k * D / (16 * k ^ 2) := by
      gcongr
      linarith
    _ = _ := by
      field_simp

/-! ## The covering argument -/

/-- Let `3 ≤ k ≤ n`, let `H` be a sparsifier of accuracy `1/(256 k²)`, and suppose that
`D = d_{k-1} > 2k`. The algorithm recovers the edges `F` that the selected candidates cut, at most
`16 k² n`, and then the edges `FZ` at the exceptional vertices and at the vertices of degree below
`D`, at most `513 k³ n`. Together these contain, for every candidate, all edges between its
nonsingleton parts. -/
theorem promise_cover (hk : 3 ≤ k) (hkn : k ≤ Fintype.card V) (hH : IsSparsifier (promiseγ k) G H)
    {D : ℕ} (hD : D = nthDeg (deg G) (k - 1)) (hDk : 2 * k < D) {F : Finset (Sym2 V)}
    (hF : F = edges G ∩ mask (select (fewSingletons H k) KPartition.large (1 / (16 * k) * D))) :
    #F ≤ 16 * k ^ 2 * Fintype.card V ∧
    ∀ FZ : Finset (Sym2 V), (∀ e, e ∈ FZ ↔ e ∈ edges G ∧ ∃ v ∈ e,
      1 / (16 * k : ℝ) * deg G v ≤ #{e ∈ F | v ∈ e} ∨ deg G v < D) →
      #FZ ≤ 513 * k ^ 3 * Fintype.card V ∧
      ∀ P ∈ fewSingletons H k, (F ∪ FZ) ∩ P.separatedLarge = edges G ∩ P.separatedLarge := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hDk' : (2 : ℝ) * k < D := by exact_mod_cast hDk
  have hopt : (minKCut G k : ℝ) ≤ (k - 1) * D := by
    have h := minKCut_le_mul_nthDeg G (by omega : 2 ≤ k) hkn
    rw [← hD] at h
    have h' : ((k - 1 : ℕ) : ℝ) = k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h']
    exact_mod_cast h
  have hD0 : (0 : ℝ) < D := by linarith
  have hcost := fun P hP => cost_lt_of_mem_fewSingletons hk hH (P := P) hP hD0 hopt
  obtain ⟨hsel, hstop⟩ :=
    isSelection_select (fewSingletons H k) KPartition.large (1 / (16 * k) * (D : ℝ))
  -- the selected cut edges
  have hFcard : (#F : ℝ) ≤ 16 * k ^ 2 * Fintype.card V := by
    have h1 := selection_count V k _ _ _ _ (by positivity) hsel
    have h2 : (#F : ℝ) ≤ ∑ P ∈ select (fewSingletons H k) KPartition.large (1 / (16 * k) * (D : ℝ)),
        (cost G P : ℝ) := by
      rw [hF]
      exact_mod_cast card_edges_inter_mask_le G _
    have h3 := sum_le_card_nsmul _ (fun P => (cost G P : ℝ)) ((k - 1) * D + D / (16 * k))
      fun P hP => (hcost P (hsel.subset hP)).le.trans (by gcongr)
    rw [nsmul_eq_mul] at h3
    calc (#F : ℝ) ≤ Fintype.card V / (1 / (16 * k) * D) * ((k - 1) * D + D / (16 * k)) := by
          refine h2.trans (h3.trans ?_)
          gcongr
          have : 0 ≤ (k - 1 : ℝ) * D := mul_nonneg (by linarith) hD0.le
          positivity
      _ = (16 * k * (k - 1) + 1) * Fintype.card V := by
          field_simp
      _ ≤ 16 * k ^ 2 * Fintype.card V := by
          gcongr
          nlinarith
  refine ⟨by exact_mod_cast hFcard, fun FZ hFZ => ⟨?_, fun P hP => ?_⟩⟩
  · -- the edges at exceptional vertices and at vertices of degree below `D`
    set X := exceptional (1 / (16 * k)) G F with hX
    set W : Finset V := {v | deg G v < D} with hW
    have h1 : #FZ ≤ ∑ v ∈ X, deg G v + ∑ v ∈ W, deg G v := by
      refine (card_le_card fun e he => ?_).trans
        ((card_edges_filter_exists_mem_le G (X ∪ W)).trans (sum_deg_union_le G X W))
      obtain ⟨he, v, hv, h⟩ := (hFZ e).mp he
      refine mem_filter.mpr ⟨he, v, hv, mem_union.mpr (h.imp (fun h => ?_) fun h => ?_)⟩
      · exact mem_filter.mpr ⟨mem_univ v, h⟩
      · exact mem_filter.mpr ⟨mem_univ v, h⟩
    have h2 : (∑ v ∈ X, deg G v : ℝ) ≤ 512 * k ^ 3 * Fintype.card V := by
      have h := mul_sum_deg_exceptional_le (1 / (16 * k)) G F
      rw [← hX, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h
      calc _ ≤ 2 * (16 * k ^ 2 * Fintype.card V) * (16 * k : ℝ) := h.trans (by gcongr)
        _ = _ := by ring
    have h3 : ∑ v ∈ W, deg G v ≤ k * Fintype.card V := by
      refine (sum_le_card_nsmul _ _ _ fun v _ => (deg_lt_card G v).le).trans ?_
      have h := (nthDeg_spec (deg G) (j := k - 1) (by omega) (by omega)).1
      rw [← hD] at h
      have h' : #W < k - 1 := by convert h
      exact Nat.mul_le_mul_right _ (by omega)
    have h4 : (#FZ : ℝ) ≤ 512 * k ^ 3 * Fintype.card V + k * Fintype.card V := by
      have h1' : (#FZ : ℝ) ≤ ∑ v ∈ X, (deg G v : ℝ) + ∑ v ∈ W, (deg G v : ℝ) := by
        exact_mod_cast h1
      have h3' : (∑ v ∈ W, (deg G v : ℝ)) ≤ k * Fintype.card V := by exact_mod_cast h3
      linarith
    have h5 : (k : ℝ) * Fintype.card V ≤ k ^ 3 * Fintype.card V := by
      gcongr
      exact le_self_pow₀ (by linarith) (by norm_num)
    have h6 : (#FZ : ℝ) ≤ 513 * k ^ 3 * Fintype.card V := by linarith
    exact_mod_cast h6
  · -- every edge between nonsingleton parts is recovered
    refine inter_eq_of_cover (union_subset (hF ▸ inter_subset_left) fun e he =>
      ((hFZ e).mp he).1) fun e he => ?_
    have h := mem_or_exists_of_separatedLarge (a := 1 / (16 * k)) (D := (D : ℝ)) hstop hcost ?_
      hP he
    · rw [← hF] at h
      refine mem_union.mpr (h.imp_right fun ⟨v, hv, h⟩ => (hFZ e).mpr
        ⟨(mem_inter.mp he).1, v, hv, h.imp (fun h => ?_) fun h => ?_⟩)
      · exact (mem_filter.mp h).2
      · exact_mod_cast h
    · intro Q hQ x hx
      have hx0 : 0 < x := hD0.trans_le hx
      have h1 : (#Q.singletons : ℝ) ≤ 2 := by exact_mod_cast (mem_filter.mp hQ).2
      have h2 : (#Q.large : ℝ) ≤ k := by
        exact_mod_cast (Nat.le_add_right _ _).trans_eq Q.card_large_add_card_singletons
      have h3 : (#Q.large - 1 : ℝ) * (D / (16 * k)) ≤ k * (x / (16 * k)) := by
        gcongr
        linarith
      have h4 : (#Q.large : ℝ) * (1 / (16 * k) * x + 1 / (16 * k) * D) ≤
          k * (1 / (16 * k) * x + 1 / (16 * k) * x) := by gcongr
      have h5 : (k : ℝ) * (x / (16 * k)) = x / 16 := by field_simp
      have h6 : (k : ℝ) * (1 / (16 * k) * x + 1 / (16 * k) * x) = x / 8 := by
        field_simp
        ring
      linarith

/-! ## Choosing the optimum -/

/-- The candidates of least base value `b`. -/
noncomputable def leastBase (ℱ : Finset (KPartition V k)) (b : KPartition V k → ℕ) :
    Finset (KPartition V k) := {P ∈ ℱ | ∀ Q ∈ ℱ, b P ≤ b Q}

/-- The pairs of vertices that are both isolated in some candidate of least base value. -/
noncomputable def isolatedPairs (ℱ : Finset (KPartition V k)) (b : KPartition V k → ℕ) :
    Finset (Sym2 V) := {e | ∃ P ∈ leastBase ℱ b, e ∈ P.isolated.sym2}

/-- The output `o`: a candidate of least base value, with its cost. If the search found an edge, the
edge joins two isolated vertices of the candidate, and the cost is one less than the base value. -/
def IsChoice (ℱ : Finset (KPartition V k)) (b : KPartition V k → ℕ) (found : Option (Sym2 V))
    (o : KPartition V k × ℕ) : Prop :=
  o.1 ∈ leastBase ℱ b ∧
    match found with
    | none => o.2 = b o.1
    | some e => e ∈ o.1.isolated.sym2 ∧ o.2 + 1 = b o.1

/-- The output is a minimum `k`-cut with its value, if some candidate is a minimum `k`-cut, and if
the base value of every candidate exceeds its cost by the number of edges between its isolated
vertices, which is at most one. -/
theorem isAnswer_epsilon [Nonempty (KPartition V k)] {ℱ : Finset (KPartition V k)}
    {b : KPartition V k → ℕ} (hb : ∀ P ∈ ℱ, cost G P + #(edges G ∩ P.isolated.sym2) = b P)
    (hone : ∀ P ∈ ℱ, #(edges G ∩ P.isolated.sym2) ≤ 1) (hopt : ∃ P ∈ ℱ, IsMinKCut G P)
    {found : Option (Sym2 V)} (hfound : (∃ e ∈ edges G ∩ isolatedPairs ℱ b, found = some e) ∨
      edges G ∩ isolatedPairs ℱ b = ∅ ∧ found = none) :
    IsAnswer G (Classical.epsilon (IsChoice ℱ b found)) := by
  obtain ⟨S, hS, hSopt⟩ := hopt
  -- it is enough to compare the cost with the optimum `S`
  suffices h : ∃ o, IsChoice ℱ b found o ∧ ∀ o, IsChoice ℱ b found o →
      o.2 = cost G o.1 ∧ cost G o.1 ≤ cost G S by
    obtain ⟨o, ho, h⟩ := h
    obtain ⟨h1, h2⟩ := h _ (Classical.epsilon_spec ⟨o, ho⟩)
    have h3 : IsMinKCut G (Classical.epsilon (IsChoice ℱ b found)).1 :=
      fun Q => h2.trans (hSopt Q)
    exact ⟨h3, h1.trans ((isMinKCut_iff G _).mp h3)⟩
  have hbS := hb S hS
  have h1S := hone S hS
  rcases hfound with ⟨e, he, rfl⟩ | ⟨hno, rfl⟩
  · obtain ⟨he, heR⟩ := mem_inter.mp he
    obtain ⟨P, hP, heP⟩ := (mem_filter.mp heR).2
    have key (Q) (hQ : Q ∈ leastBase ℱ b) (heQ : e ∈ Q.isolated.sym2) :
        cost G Q + 1 = b Q ∧ b Q ≤ b S := by
      obtain ⟨hQ, hmin⟩ := mem_filter.mp hQ
      have h1 := hb Q hQ
      have h2 := hone Q hQ
      have h3 : 0 < #(edges G ∩ Q.isolated.sym2) := card_pos.mpr ⟨e, mem_inter.mpr ⟨he, heQ⟩⟩
      exact ⟨by omega, hmin S hS⟩
    refine ⟨(P, cost G P), ⟨hP, heP, (key P hP heP).1⟩, fun o ⟨h1, h2, h3⟩ => ?_⟩
    obtain ⟨h4, h5⟩ := key o.1 h1 h2
    omega
  · obtain ⟨P, hP, hmin⟩ := exists_min_image ℱ b ⟨S, hS⟩
    have key (Q) (hQ : Q ∈ leastBase ℱ b) : cost G Q = b Q := by
      have h1 := hb Q (mem_filter.mp hQ).1
      have h2 : edges G ∩ Q.isolated.sym2 = ∅ := by
        refine eq_empty_of_forall_notMem fun e he => ?_
        obtain ⟨he, heQ⟩ := mem_inter.mp he
        exact notMem_empty e (hno ▸ mem_inter.mpr ⟨he, mem_filter.mpr ⟨mem_univ e, Q, hQ, heQ⟩⟩)
      rwa [h2, card_empty, add_zero] at h1
    refine ⟨(P, b P), ⟨mem_filter.mpr ⟨hP, hmin⟩, rfl⟩, fun o ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩
    · exact h2.trans (key o.1 h1).symm
    · have h3 := key o.1 h1
      have h4 := (mem_filter.mp h1).2
      by_cases h5 : S ∈ leastBase ℱ b
      · have := key S h5
        have := h4 S hS
        omega
      · have h6 : b o.1 < b S := by
          by_contra! h6
          exact h5 (mem_filter.mpr ⟨hS, fun Q hQ => h6.trans (h4 Q hQ)⟩)
        omega

end

/-! ## The algorithm -/

variable {n k : ℕ}

/-- The algorithm of Theorem 18, once `H` is known. The subroutine `small` handles the graphs with
`d_{k-1} ≤ 2k`, for which `λ_k(G) < 2k²`. -/
noncomputable def promiseAlgorithm [Nonempty (KPartition (Fin n) k)]
    (small : Alg (Fin n) (KPartition (Fin n) k × ℕ)) (H : WeightedGraph (Fin n)) :
    Alg (Fin n) (KPartition (Fin n) k × ℕ) := do
  let d ← degrees
  let D := nthDeg d (k - 1)
  if D ≤ 2 * k then small else
    let F ← recover d
      (mask (select (fewSingletons H k) KPartition.large (1 / (16 * k) * D)))
    let FZ ← recover d
      {e | ∃ v ∈ e, 1 / (16 * k : ℝ) * d v ≤ #{e ∈ F | v ∈ e} ∨ d v < D}
    let b (P : KPartition (Fin n) k) : ℕ := ∑ v ∈ P.isolated, d v + #((F ∪ FZ) ∩ P.separatedLarge)
    let found ← findEdge d (isolatedPairs (fewSingletons H k) b)
    return Classical.epsilon (IsChoice (fewSingletons H k) b found)

/-- Let `3 ≤ k ≤ n`. If `H` is a sparsifier of `G` of accuracy `1/(256 k²)`, and some minimum
`k`-cut of `G` has at most two singleton parts, then the algorithm finds a minimum `k`-cut and its
value. -/
theorem promiseAlgorithm_spec [Nonempty (KPartition (Fin n) k)] (hk : 3 ≤ k) (hkn : k ≤ n)
    {small : Alg (Fin n) (KPartition (Fin n) k × ℕ)} {b₀ : ℕ}
    (hsmall : ∀ G, minKCut G k < 2 * k ^ 2 →
      small.cost (cutSize G) ≤ b₀ ∧ IsAnswer G (small.eval (cutSize G)))
    {G : SimpleGraph (Fin n)} (hG : HasOptimumWithAtMostTwoSingletons k G)
    {H : WeightedGraph (Fin n)} (hH : IsSparsifier (promiseγ k) G H) :
    (promiseAlgorithm small H).cost (cutSize G) ≤ n + (b₀ + (recoveryCost n (16 * k ^ 2 * n) +
      (recoveryCost n (513 * k ^ 3 * n) + (n * (2 * (Nat.clog 2 n + 1)) + 0)))) ∧
    IsAnswer G ((promiseAlgorithm small H).eval (cutSize G)) := by
  have hcard : k ≤ Fintype.card (Fin n) := by simpa
  refine bind_spec (eval_degrees G) (by simp) (ite_spec (fun hD => hsmall G ?_) fun hD => ?_)
  · have h1 := minKCut_le_mul_nthDeg G (by omega : 2 ≤ k) hcard
    have h2 : (k - 1) * nthDeg (deg G) (k - 1) ≤ (k - 1) * (2 * k) := Nat.mul_le_mul_left _ hD
    have h3 : (k - 1) * (2 * k) < 2 * k ^ 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      nlinarith
    omega
  · obtain ⟨hF, hcover⟩ := promise_cover hk hcard hH rfl (not_le.mp hD) rfl
    rw [Fintype.card_fin] at hF
    refine recover_step rfl hF ?_
    generalize edges G ∩ mask _ = F at *
    obtain ⟨hFZ, hcover⟩ := hcover (edges G ∩ ({e | ∃ v ∈ e, 1 / (16 * k : ℝ) * deg G v ≤
      #{e ∈ F | v ∈ e} ∨ deg G v < nthDeg (deg G) (k - 1)} : Finset (Sym2 (Fin n))))
      (fun e => by rw [mem_inter, mem_filter_univ])
    rw [Fintype.card_fin] at hFZ
    refine recover_step rfl hFZ (bind_spec rfl (cost_findEdge_le _ _ _) ⟨le_rfl, ?_⟩)
    refine isAnswer_epsilon (fun P hP => ?_) (fun P hP => ?_) ?_ (findEdge_spec rfl _)
    · rw [hcover P hP]
      exact cost_add_card_inter_sym2 G P
    · exact card_inter_sym2_le_one G ((card_isolated P).trans_le (mem_filter.mp hP).2)
    · obtain ⟨P, hP, hP₂⟩ := hG
      have h1 := promiseγ_pos hk
      have h2 := promiseγ_le hk
      exact ⟨P, mem_filter.mpr ⟨hH.mem_candidateFamily h1.le (by linarith) hP, hP₂⟩, hP⟩

/-- **Theorem 18** (`thm:two-singleton-promise`). -/
theorem two_singleton_promise : Statement.two_singleton_promise := by
  intro k hk c hc
  obtain ⟨C, a, hC⟩ := rsw_sparsifier c hc
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨|C| * (256 * k ^ 2) ^ 2 + (1 + 42 * k ^ 2 + (6 * (16 * k ^ 2) + 2) +
    (6 * (513 * k ^ 3) + 2) + 8), a + 1, fun n hkn => ?_⟩
  have hcard : k ≤ Fintype.card (Fin n) := by simpa
  have : Nonempty (KPartition (Fin n) k) := (nonempty_kPartition_iff (by omega)).mpr hcard
  obtain ⟨q, hq, hsp⟩ := hC n (promiseγ k) (by omega) (promiseγ_pos hk)
    ((promiseγ_le hk).trans_lt (by norm_num))
  obtain ⟨small, hsmall⟩ := (detSolvable_of_minKCut_lt (n := n) (k := k) (r := 2 * k ^ 2)
    (by omega) hkn (by nlinarith)).exists_program
  refine ⟨_, ?_, hsp.andThen (fun _ _ => trivial) (promiseAlgorithm small)
    fun G hG H hGH => promiseAlgorithm_spec hk hkn hsmall hG hGH.1⟩
  -- the number of queries
  have hn : 3 ≤ n := hk.trans hkn
  have h1 := one_le_log hn
  have h2 := clog_le_log (show 2 ≤ n by omega)
  have h3 := recoveryCost_le hn (16 * k ^ 2)
  have h4 := recoveryCost_le hn (513 * k ^ 3)
  push_cast at h3 h4 ⊢
  set ℓ := Real.log n
  have h5 : (n : ℝ) ≤ n * ℓ := le_mul_of_one_le_right (by positivity) h1
  have h6 : 2 * (k : ℝ) ^ 2 * (n * (6 + 5 * Nat.clog 2 n)) ≤ 42 * k ^ 2 * (n * ℓ) :=
    calc _ ≤ 2 * (k : ℝ) ^ 2 * (n * (6 * ℓ + 5 * (3 * ℓ))) := by
          gcongr
          linarith
      _ = _ := by ring
  have h7 : (n : ℝ) * (2 * (Nat.clog 2 n + 1)) ≤ 8 * (n * ℓ) :=
    calc _ ≤ (n : ℝ) * (2 * (3 * ℓ + ℓ)) := by gcongr
      _ = _ := by ring
  have h8 : (q : ℝ) ≤ |C| * (256 * k ^ 2) ^ 2 * (n * ℓ ^ (a + 1)) := by
    have hγ : (n / promiseγ k ^ 2 : ℝ) = (256 * k ^ 2) ^ 2 * n := by
      rw [promiseγ]
      field_simp
    rw [hγ] at hq
    calc _ ≤ |C| * ((256 * k ^ 2) ^ 2 * n) * ℓ ^ (a + 1) := by
          refine hq.trans ?_
          gcongr
          · exact le_abs_self C
          · omega
      _ = _ := by ring
  have h9 : n * ℓ ≤ n * ℓ ^ (a + 1) := by
    gcongr
    exact le_self_pow₀ h1 (by omega)
  have h10 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ 1 + 42 * k ^ 2 +
    (6 * (16 * k ^ 2) + 2) + (6 * (513 * k ^ 3) + 2) + 8 by positivity)
  linarith

end ExactKCut
