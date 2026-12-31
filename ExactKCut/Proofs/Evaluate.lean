import ExactKCut.Proofs.Cover

/-!
# Lemma 17, second sentence: Algorithm 2 evaluates the candidates exactly
-/

namespace ExactKCut

open Finset CutQueryComplexity Checks
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- A partition with exactly one singleton part `{s}` costs `d(s)` plus the edges between its other
parts. -/
theorem cost_of_card_singletons_eq_one (G : SimpleGraph V) {P : KPartition V k}
    (h : #P.singletons = 1) :
    cost G P = ∑ v ∈ P.isolated, deg G v + #(edges G ∩ P.separatedLarge) := by
  have h0 : edges G ∩ P.isolated.sym2 = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    induction e with | _ a b
    simp only [mem_inter, mem_edges, mk_mem_sym2_iff] at he
    exact he.1.ne (card_le_one.mp ((card_isolated P).trans h).le a he.2.1 b he.2.2)
  rw [← cost_add_card_inter_sym2, h0, card_empty, add_zero]

omit [Fintype V] in
/-- If the recovered edges `F' ⊆ E` contain all edges of `E` in `S`, then `F'` and `E` agree on
`S`. -/
theorem inter_eq_of_cover {E F' S : Finset (Sym2 V)} (hF : F' ⊆ E) (h : ∀ e ∈ E ∩ S, e ∈ F') :
    F' ∩ S = E ∩ S :=
  Subset.antisymm (inter_subset_inter_right hF)
    fun e he => mem_inter.mpr ⟨h e he, (mem_inter.mp he).2⟩

/-- **Lemma 17** (`lem:evaluate-correct`), its second sentence, and the caps after it. -/
theorem evaluate_correct : Statement.evaluate_correct := by
  intro V _ _ G H 𝒦₀ 𝒦₁ best hn hD hH h₀ h₁ hbest hbest'
  obtain ⟨hF₀, hX₀, hc₀, -⟩ := cover0 V G H 𝒦₀ hn (by omega) hH h₀
  obtain ⟨hF₁, hX₁, hc₁, -⟩ := cover1 V G H 𝒦₁ hn hD hH h₁
  intro n F₀ F₁ Z FZ
  -- the edges at `Z`
  have hFZ : #FZ ≤ 8705 * n :=
    calc #FZ ≤ ∑ v ∈ Z, deg G v := card_edges_filter_exists_mem_le G Z
      _ ≤ ∑ v ∈ exceptional α G F₀, deg G v + ∑ v ∈ exceptional α G F₁, deg G v +
          ∑ v ∈ lowVerts G, deg G v :=
        (sum_deg_union_le G _ _).trans (Nat.add_le_add_right (sum_deg_union_le G _ _) _)
      _ ≤ 4352 * n + 4352 * n + n :=
        add_le_add (add_le_add hX₀.le hX₁.le) (sum_deg_lowVerts_le G (by omega))
      _ = 8705 * n := by ring
  -- the computed costs are exact
  have hF₀E : F₀ ∪ FZ ⊆ edges G := union_subset inter_subset_left (filter_subset _ _)
  have hF₁E : F₁ ∪ FZ ⊆ edges G := union_subset inter_subset_left (filter_subset _ _)
  have hval : ∀ P ∈ candidatesWith H 0 ∪ candidatesWith H 1,
      evaluate (deg G) F₀ F₁ FZ P = cost G P := by
    intro P hP
    rcases mem_union.mp hP with hP | hP
    · have hs : P.singletons = ∅ := card_eq_zero.mp (mem_filter.mp hP).2
      rw [evaluate, ite_eq_left hs, cost, crossing, inter_eq_of_cover hF₀E]
      intro e he
      refine mem_union.mpr ((hc₀ P hP e he).imp_right fun ⟨v, hv, hvZ⟩ => ?_)
      refine mem_filter.mpr ⟨(mem_inter.mp he).1, v, hv, ?_⟩
      simp only [Z, mem_union] at hvZ ⊢
      tauto
    · have hs : #P.singletons = 1 := (mem_filter.mp hP).2
      have hs' : P.singletons ≠ ∅ := fun h => by simp [h] at hs
      rw [evaluate, ite_eq_right hs', cost_of_card_singletons_eq_one G hs, inter_eq_of_cover hF₁E]
      intro e he
      refine mem_union.mpr ((hc₁ P hP e he).imp_right fun ⟨v, hv, hvZ⟩ => ?_)
      refine mem_filter.mpr ⟨(mem_inter.mp he).1, v, hv, ?_⟩
      simp only [Z, mem_union] at hvZ ⊢
      tauto
  refine ⟨hF₀.le, hF₁.le, hFZ, ?_⟩
  rintro o ⟨ho, hobest, hoall⟩
  have hexact : o.2 = cost G o.1 := by
    rcases ho with rfl | ⟨hmem, ho⟩
    · exact hbest'
    · rw [ho, hval _ hmem]
  -- some minimum 3-cut is a candidate, so the output costs at most `λ₃`
  have : Nonempty (KPartition V 3) := ⟨best.1⟩
  obtain ⟨P, hP, hPcost⟩ := exists_isMinKCut G (k := 3)
  have hle : o.2 ≤ cost G P := by
    by_cases h2 : 2 ≤ #P.singletons
    · exact hobest.trans (hbest' ▸ hbest.2 P h2)
    · have hPH := (candidates V G H hn hH).1 P hP
      have hmem : P ∈ candidatesWith H 0 ∪ candidatesWith H 1 := by
        simp only [candidatesWith, mem_union, mem_filter, hPH, true_and]
        omega
      exact (hoall P hmem).trans_eq (hval P hmem)
  have hge := minKCut_le G o.1
  exact ⟨(isMinKCut_iff G o.1).mpr (by omega), by omega⟩

end ExactKCut
