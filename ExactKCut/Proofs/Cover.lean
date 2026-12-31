import ExactKCut.Proofs.Candidates
import ExactKCut.Proofs.Selection

/-!
# The covering lemmas: Lemmas 14 and 15

The covering argument is proved for `k`-partitions, for all constants that satisfy one inequality.
The two lemmas are its instances for `k = 3`, with no singleton part and with one.
-/

namespace ExactKCut

open Finset CutQueryComplexity Checks
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-! ## Counting the edges of a selection -/

theorem Selects.subset {ℱ 𝒦 : Finset (KPartition V k)} {rel : KPartition V k → Finset (Fin k)}
    {q : ℝ} (h : Selects ℱ rel q 𝒦) : 𝒦 ⊆ ℱ := by
  induction h with
  | start => exact empty_subset _
  | step _ hP _ ih => exact insert_subset (mem_sdiff.mp hP).1 ih

/-- `|F(𝒦)|` is at most the total cost of `𝒦`. -/
theorem card_edges_inter_mask_le (G : SimpleGraph V) (𝒦 : Finset (KPartition V k)) :
    #(edges G ∩ mask 𝒦) ≤ ∑ P ∈ 𝒦, cost G P := by
  refine (card_le_card fun e he => ?_).trans card_biUnion_le
  obtain ⟨he, hm⟩ := mem_inter.mp he
  obtain ⟨P, hP, hs⟩ := (mem_filter.mp hm).2
  exact mem_biUnion.mpr ⟨P, hP, mem_inter.mpr ⟨he, hs⟩⟩

/-- `a` times the total degree of the exceptional vertices of `F` is at most `2 |F|`. -/
theorem mul_sum_deg_exceptional_le (a : ℝ) (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    a * ∑ v ∈ exceptional a G F, (deg G v : ℝ) ≤ 2 * #F := by
  rw [mul_sum]
  calc ∑ v ∈ exceptional a G F, a * (deg G v : ℝ)
      ≤ ∑ v ∈ exceptional a G F, (#{e ∈ F | v ∈ e} : ℝ) :=
        sum_le_sum fun v hv => (mem_filter.mp hv).2
    _ ≤ ∑ v, (#{e ∈ F | v ∈ e} : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    _ ≤ 2 * #F := by exact_mod_cast sum_card_filter_mem_le F

/-! ## The covering argument -/

variable {G : SimpleGraph V}

/-- If `u` is not exceptional, and a set `T` meets its atom in fewer than `q` vertices, then `u` has
fewer than `a d(u) + q` neighbours in `T`: its edges to the rest of `T` lie in `F(𝒦)`. -/
theorem degIn_lt {𝒦 : Finset (KPartition V k)} {a q : ℝ} {u : V} {T : Finset V}
    (hu : u ∉ exceptional a G (edges G ∩ mask 𝒦)) (hT : #(atom 𝒦 u ∩ T) < q) :
    degIn G u T < a * deg G u + q := by
  have h1 : #{e ∈ edges G ∩ mask 𝒦 | u ∈ e} < a * deg G u := by simpa [exceptional] using hu
  have h2 : degIn G u T ≤ #{e ∈ edges G ∩ mask 𝒦 | u ∈ e} + #(atom 𝒦 u ∩ T) := by
    rw [card_filter_mem]
    refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
    obtain ⟨hwT, huw⟩ := mem_filter.mp hw
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_inter, mem_edges, mem_mask_iff]
    tauto
  have h3 : (degIn G u T : ℝ) ≤ #{e ∈ edges G ∩ mask 𝒦 | u ∈ e} + #(atom 𝒦 u ∩ T) := by
    exact_mod_cast h2
  linarith

/-- **The covering argument.** Suppose that Algorithm 1, with the large parts relevant, has stopped
at `𝒦`, that every member of `ℱ` costs less than `λ_k + δ`, and that the constants satisfy `hnum`.
Then an edge between two large parts of a member of `ℱ` lies in `F(𝒦)`, or one of its endpoints is
exceptional or has degree below `D`. Otherwise some endpoint `u` has few neighbours in its own part,
and by `hnum` moving `u` to another part would beat the optimum. -/
theorem mem_or_exists_of_separatedLarge {ℱ 𝒦 : Finset (KPartition V k)} {a q δ D : ℝ}
    (hstop : ∀ P ∈ ℱ \ 𝒦, ¬ Splits 𝒦 P.large q P)
    (hcost : ∀ P ∈ ℱ, cost G P < minKCut G k + δ)
    (hnum : ∀ P ∈ ℱ, ∀ d : ℝ, D ≤ d →
      (#P.large - 1) * δ + #P.large * (a * d + q) + #P.singletons ≤ d)
    {P : KPartition V k} (hP : P ∈ ℱ) {e : Sym2 V} (he : e ∈ edges G ∩ P.separatedLarge) :
    e ∈ edges G ∩ mask 𝒦 ∨
      ∃ v ∈ e, v ∈ exceptional a G (edges G ∩ mask 𝒦) ∨ deg G v < D := by
  have key (u : V) (hu : P.label u ∈ P.large) (hq : #(atom 𝒦 u ∩ P.part (P.label u)) < q)
      (hX : u ∉ exceptional a G (edges G ∩ mask 𝒦)) (hD : D ≤ deg G u) : False := by
    have h1 := deg_le_of_large (G := G) hu
    have h2 := degIn_lt hX hq
    have h3 := hnum P hP _ hD
    have ht : (1 : ℝ) ≤ #P.large := by exact_mod_cast card_pos.mpr ⟨_, hu⟩
    have h4 : (#P.large - 1 : ℝ) * (cost G P - minKCut G k) ≤ (#P.large - 1) * δ :=
      mul_le_mul_of_nonneg_left (by linarith [hcost P hP]) (by linarith)
    have h5 : #P.large * degIn G u (P.part (P.label u)) < #P.large * (a * deg G u + q) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    linarith
  induction e with | _ u v
  obtain ⟨huv, hs⟩ := mem_inter.mp he
  obtain ⟨hs, hl⟩ := mem_filter.mp hs
  have hu := P.notMem_singletons.mp (mt P.mem_isolated.mpr (hl u (Sym2.mem_mk_left u v)))
  have hv := P.notMem_singletons.mp (mt P.mem_isolated.mpr (hl v (Sym2.mem_mk_right u v)))
  by_contra! hcon
  obtain ⟨hF, hcon⟩ := hcon
  obtain ⟨huX, huD⟩ := hcon u (Sym2.mem_mk_left u v)
  obtain ⟨hvX, hvD⟩ := hcon v (Sym2.mem_mk_right u v)
  -- the endpoints lie in one atom, and `P` was not selected
  have hm : s(u, v) ∉ mask 𝒦 := fun h => hF (mem_inter.mpr ⟨huv, h⟩)
  have hPK : P ∉ 𝒦 := fun h => hm (mem_filter.mpr ⟨mem_univ _, P, h, hs⟩)
  have hatom : atom 𝒦 v = atom 𝒦 u := by
    have h : ∀ Q ∈ 𝒦, Q.label v = Q.label u := by simpa [mem_mask_iff, atom] using hm
    ext w
    simp only [atom, mem_filter_univ]
    exact forall₂_congr fun Q hQ => by rw [h Q hQ]
  have hns := hstop P (mem_sdiff.mpr ⟨hP, hPK⟩)
  by_cases hq : q ≤ #(atom 𝒦 u ∩ P.part (P.label u))
  · refine key v hv ?_ hvX hvD
    rw [hatom]
    by_contra! h
    exact hns ⟨u, _, hu, _, hv, mem_separated.mp hs, hq, h⟩
  · exact key u hu (not_le.mp hq) huX huD

/-! ## The constants for `k = 3` -/

/-- At most one vertex has degree below `D`, so these vertices meet at most `n` edges. -/
theorem sum_deg_lowVerts_le (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    ∑ v ∈ lowVerts G, deg G v ≤ Fintype.card V := by
  refine (sum_le_card_nsmul _ _ _ fun v _ => (deg_lt_card G v).le).trans ?_
  exact (Nat.mul_le_mul_right _ (card_lowVerts_le_one G hn)).trans_eq (one_mul _)

/-- The part common to Lemmas 14 and 15. The hypothesis `hnum` is that of the covering argument,
with the paper's constants. -/
theorem isCover_of_isSelection {H : WeightedGraph V} {ℱ 𝒦 : Finset (KPartition V 3)}
    {rel : KPartition V 3 → Finset (Fin 3)} {E : KPartition V 3 → Finset (Sym2 V)}
    (hn : 3 ≤ Fintype.card V) (hD : 1 ≤ secondDeg G) (hH : IsSparsifier γ G H)
    (hℱ : ℱ ⊆ candidateFamily H 3 τ) (hsel : IsSelection ℱ rel (α * secondDeg G) 𝒦)
    (hrel : ∀ P ∈ ℱ, rel P = P.large) (hE : ∀ P ∈ ℱ, E P = edges G ∩ P.separatedLarge)
    (hnum : ∀ P ∈ ℱ, ∀ d : ℝ, secondDeg G ≤ d → (#P.large - 1) * (secondDeg G / 8 : ℝ) +
      #P.large * (α * d + α * secondDeg G) + #P.singletons ≤ d) :
    IsCover G ℱ 𝒦 E := by
  have hcost : ∀ P ∈ ℱ, cost G P < minKCut G 3 + (secondDeg G / 8 : ℝ) :=
    fun P hP => (candidates V G H hn hH).2 hD P (hℱ hP)
  have hD' : (1 : ℝ) ≤ secondDeg G := by exact_mod_cast hD
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  -- the edges cut by the selected partitions
  have hF : #(edges G ∩ mask 𝒦) < 68 * Fintype.card V := by
    have h1 := selection_count V 3 ℱ 𝒦 rel _ (by rw [α]; positivity) hsel.1
    rw [le_div_iff₀ (by rw [α]; positivity), α] at h1
    have h2 : (#(edges G ∩ mask 𝒦) : ℝ) ≤ ∑ P ∈ 𝒦, (cost G P : ℝ) := by
      exact_mod_cast card_edges_inter_mask_le G 𝒦
    have h3 : (#(edges G ∩ mask 𝒦) : ℝ) < 68 * Fintype.card V := by
      rcases 𝒦.eq_empty_or_nonempty with rfl | hne
      · rw [sum_empty] at h2
        linarith
      · have h4 : ∑ P ∈ 𝒦, (cost G P : ℝ) < ∑ P ∈ 𝒦, (17 / 8 * secondDeg G : ℝ) :=
          sum_lt_sum_of_nonempty hne fun P hP => by
            linarith [hcost P (hsel.1.subset hP), minKCut_le_two_mul_secondDeg G hn]
        rw [sum_const, nsmul_eq_mul] at h4
        linarith
    exact_mod_cast h3
  -- the exceptional vertices
  have hX : ∑ v ∈ exceptional α G (edges G ∩ mask 𝒦), deg G v < 4352 * Fintype.card V := by
    have h1 := mul_sum_deg_exceptional_le α G (edges G ∩ mask 𝒦)
    have h2 : (#(edges G ∩ mask 𝒦) : ℝ) < 68 * Fintype.card V := by exact_mod_cast hF
    rw [α] at h1 ⊢
    have h3 : ∑ v ∈ exceptional (1 / 32) G (edges G ∩ mask 𝒦), (deg G v : ℝ) <
        4352 * Fintype.card V := by linarith
    exact_mod_cast h3
  -- every edge of a candidate is covered
  have hcov : ∀ P ∈ ℱ, ∀ e ∈ E P, e ∈ edges G ∩ mask 𝒦 ∨
      ∃ v ∈ e, v ∈ exceptional α G (edges G ∩ mask 𝒦) ∪ lowVerts G := by
    intro P hP e he
    rw [hE P hP] at he
    refine (mem_or_exists_of_separatedLarge (fun Q hQ => ?_) hcost hnum hP he).imp_right ?_
    · rw [← hrel Q (mem_sdiff.mp hQ).1]
      exact hsel.2 Q hQ
    · rintro ⟨v, hv, h⟩
      refine ⟨v, hv, mem_union.mpr (h.imp_right fun h => ?_)⟩
      rw [lowVerts, mem_filter_univ]
      exact_mod_cast h
  refine ⟨hF, hX, hcov, ?_⟩
  have h1 : ℱ.biUnion E ⊆ (edges G ∩ mask 𝒦) ∪
      {e ∈ edges G | ∃ v ∈ e, v ∈ exceptional α G (edges G ∩ mask 𝒦) ∪ lowVerts G} := by
    intro e he
    obtain ⟨P, hP, heP⟩ := mem_biUnion.mp he
    refine mem_union.mpr ((hcov P hP e heP).imp_right fun h => mem_filter.mpr ⟨?_, h⟩)
    rw [hE P hP] at heP
    exact (mem_inter.mp heP).1
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_edges_filter_exists_mem_le G
    (exceptional α G (edges G ∩ mask 𝒦) ∪ lowVerts G)
  have h4 := sum_deg_union_le G (exceptional α G (edges G ∩ mask 𝒦)) (lowVerts G)
  have h5 := sum_deg_lowVerts_le G (by omega)
  omega

/-- **Lemma 14** (`lem:cover0`). -/
theorem cover0 : Statement.cover0 := by
  intro V _ _ G H 𝒦 hn hD hH hsel
  have hs : ∀ P ∈ candidatesWith H 0, P.singletons = ∅ :=
    fun P hP => card_eq_zero.mp (mem_filter.mp hP).2
  have hl : ∀ P ∈ candidatesWith H 0, P.large = univ :=
    fun P hP => by rw [← compl_eq_empty_iff, P.compl_large, hs P hP]
  refine isCover_of_isSelection hn hD hH (filter_subset _ _) hsel (fun P hP => (hl P hP).symm)
    (fun P hP => ?_) fun P hP d hd => ?_
  · refine congrArg (edges G ∩ ·) (filter_true_of_mem fun e _ v _ => ?_).symm
    rw [P.mem_isolated, hs P hP]
    exact notMem_empty _
  · rw [hl P hP, hs P hP, card_univ, Fintype.card_fin, card_empty, α]
    push_cast
    linarith

/-- **Lemma 15** (`lem:cover1`). -/
theorem cover1 : Statement.cover1 := by
  intro V _ _ G H 𝒦 hn hD hH hsel
  refine isCover_of_isSelection hn (by omega) hH (filter_subset _ _) hsel (fun _ _ => rfl)
    (fun _ _ => rfl) fun P hP d hd => ?_
  have h1 : #P.singletons = 1 := (mem_filter.mp hP).2
  have h2 : #P.large = 2 := by
    have := P.card_large_add_card_singletons
    omega
  have hD' : (2 : ℝ) ≤ secondDeg G := by exact_mod_cast hD
  rw [h1, h2, α]
  push_cast
  linarith

end ExactKCut
