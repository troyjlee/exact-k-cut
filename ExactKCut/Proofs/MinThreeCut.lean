import ExactKCut.Proofs.Certificate
import ExactKCut.Proofs.Evaluate
import ExactKCut.Proofs.Sparsifier
import ExactKCut.Proofs.TwoSingletons

/-!
# Theorem 1: minimum 3-cut with near-linearly many cut queries

Algorithm 2 as a query program. It starts from a weighted graph `H` and is correct whenever `H` is a
sparsifier of `G`, so it errs with at most the probability that `H` is not one.

Two details differ from the paper, and neither changes the bounds. The sparsifier is found first,
even if `D ≤ 1`, when it is not needed. And there is one cap on all queries made after that, instead
of one for each recovery (Remark 9). A sparsifier `H` never leads to the cap. If another `H` does,
the output is a fixed one, instead of the best partition with two singleton parts (Lemma 16).
-/

namespace ExactKCut

open Finset CutQueryComplexity Checks
open scoped Classical

theorem exists_isCheapest {V : Type} [Fintype V] [DecidableEq V] (H : WeightedGraph V)
    (value : KPartition V 3 → ℕ) (best : KPartition V 3 × ℕ) : ∃ o, IsCheapest H value best o := by
  obtain ⟨o, ho, hmin⟩ := exists_min_image (insert best
    ((candidatesWith H 0 ∪ candidatesWith H 1).image fun P => (P, value P))) Prod.snd
    (insert_nonempty _ _)
  refine ⟨o, ?_, hmin _ (mem_insert_self _ _), fun P hP =>
    hmin (P, value P) (mem_insert_of_mem (mem_image_of_mem _ hP))⟩
  rcases mem_insert.mp ho with rfl | ho
  · exact .inl rfl
  · obtain ⟨P, hP, rfl⟩ := mem_image.mp ho
    exact .inr ⟨hP, rfl⟩

variable {n : ℕ}

/-! ## The parts of Algorithm 2 that need no queries

For a graph with the degrees `d`: the pair sets in which **Algorithm 2** recovers the edges, and its
last line. The quantum algorithm of Theorem 2 uses them too. -/

section parts

variable (H : WeightedGraph (Fin n)) (d : Fin n → ℕ)

/-- The pairs separated by the candidates selected among those without singleton parts. -/
noncomputable def pairs₀ : Finset (Sym2 (Fin n)) :=
  mask (select (candidatesWith H 0) (fun _ => univ) (α * nthDeg d 2))

/-- The pairs separated by the candidates selected among those with one singleton part. -/
noncomputable def pairs₁ : Finset (Sym2 (Fin n)) :=
  mask (select (candidatesWith H 1) KPartition.large (α * nthDeg d 2))

/-- The pairs with an endpoint in `Z`: a vertex that is exceptional for `F₀` or for `F₁`, or has
degree below `D`. -/
noncomputable def pairsZ (F₀ F₁ : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  {e | ∃ v ∈ e, α * d v ≤ #{e ∈ F₀ | v ∈ e} ∨ α * d v ≤ #{e ∈ F₁ | v ∈ e} ∨ d v < nthDeg d 2}

/-- A cheapest option, among `best` and the candidates with at most one singleton part, by the costs
computed from the recovered edges. -/
noncomputable def cheapest (best : KPartition (Fin n) 3 × ℕ) (F₀ F₁ FZ : Finset (Sym2 (Fin n))) :
    KPartition (Fin n) 3 × ℕ :=
  (exists_isCheapest H (evaluate d F₀ F₁ FZ) best).choose

end parts

/-- Let `G` have at least three vertices and `D ≥ 2`, let `H` be a sparsifier of `G`, and let `best`
be a cheapest partition with at least two singleton parts, with its cost. Then Algorithm 2 recovers
at most `68 n`, `68 n` and `8705 n` edges, and outputs a minimum 3-cut with its value. -/
theorem cheapest_correct {G : SimpleGraph (Fin n)} {H : WeightedGraph (Fin n)}
    {best : KPartition (Fin n) 3 × ℕ} (hn : 3 ≤ n) (hD : 2 ≤ nthDeg (deg G) 2)
    (hH : IsSparsifier γ G H) (hbest : IsBestTwoSingleton G best.1)
    (hbest' : best.2 = cost G best.1) :
    let F₀ := edges G ∩ pairs₀ H (deg G)
    let F₁ := edges G ∩ pairs₁ H (deg G)
    let FZ := edges G ∩ pairsZ (deg G) F₀ F₁;
    #F₀ ≤ 68 * n ∧ #F₁ ≤ 68 * n ∧ #FZ ≤ 8705 * n ∧
      IsAnswer G (cheapest H (deg G) best F₀ F₁ FZ) := by
  obtain ⟨hF₀, hF₁, hFZ, hans⟩ := evaluate_correct _ G H _ _ _ (by simpa) hD hH
    (isSelection_select _ _ _) (isSelection_select _ _ _) hbest hbest'
  rw [Fintype.card_fin] at hF₀ hF₁ hFZ
  intro F₀ F₁ FZ
  obtain ⟨FZ', hmem, hFZ, hans⟩ : ∃ FZ' : Finset (Sym2 (Fin n)),
      (∀ e, e ∈ FZ' ↔ e ∈ edges G ∧
        ∃ v ∈ e, v ∈ exceptional α G F₀ ∪ exceptional α G F₁ ∪ lowVerts G) ∧
      #FZ' ≤ 8705 * n ∧ ∀ o, IsCheapest H (evaluate (deg G) F₀ F₁ FZ') best o → IsAnswer G o := by
    refine ⟨_, ?_, hFZ, hans⟩
    exact fun e => @mem_filter _ _ (_) _ _
  have hlow (v : Fin n) : v ∈ lowVerts G ↔ deg G v < nthDeg (deg G) 2 := mem_filter_univ v
  have hZ : FZ = FZ' := by
    ext e
    simp only [FZ, pairsZ, hmem, hlow, mem_inter, mem_filter, mem_univ, true_and, mem_union,
      exceptional, or_assoc]
  exact ⟨hF₀, hF₁, hZ ▸ hFZ, hans _ (hZ ▸ (exists_isCheapest H _ best).choose_spec)⟩

/-- The algorithm of Theorem 1, once `H` is known: the degrees, the case `D ≤ 1`, and
**Algorithm 2**. Two subroutines are parameters: `base` handles the graphs with `λ₃(G) ≤ 2`, and
`two d` is the algorithm of Lemma 12 for the degrees `d`. -/
noncomputable def algorithm2 (base : Alg (Fin n) (KPartition (Fin n) 3 × ℕ))
    (two : (Fin n → ℕ) → Alg (Fin n) (KPartition (Fin n) 3 × ℕ)) (H : WeightedGraph (Fin n)) :
    Alg (Fin n) (KPartition (Fin n) 3 × ℕ) := do
  let d ← degrees
  if nthDeg d 2 ≤ 1 then base else
    let best ← two d
    let F₀ ← recover d (pairs₀ H d)
    let F₁ ← recover d (pairs₁ H d)
    let FZ ← recover d (pairsZ d F₀ F₁)
    return cheapest H d best F₀ F₁ FZ

/-- If `H` is a sparsifier of `G`, the algorithm finds a minimum 3-cut and its value. -/
theorem algorithm2_spec {base : Alg (Fin n) (KPartition (Fin n) 3 × ℕ)}
    {two : (Fin n → ℕ) → Alg (Fin n) (KPartition (Fin n) 3 × ℕ)} {b₀ b₁ : ℕ} (hn : 3 ≤ n)
    (hbase : ∀ G, minKCut G 3 < 3 →
      base.cost (cutSize G) ≤ b₀ ∧ IsAnswer G (base.eval (cutSize G)))
    (htwo : ∀ d G, deg G = d → (two d).cost (cutSize G) ≤ b₁ ∧
      IsBestTwoSingleton G ((two d).eval (cutSize G)).1 ∧
      ((two d).eval (cutSize G)).2 = cost G ((two d).eval (cutSize G)).1)
    {G : SimpleGraph (Fin n)} {H : WeightedGraph (Fin n)} (hH : IsSparsifier γ G H) :
    (algorithm2 base two H).cost (cutSize G) ≤ n + (b₀ + (b₁ + (recoveryCost n (68 * n) +
      (recoveryCost n (68 * n) + (recoveryCost n (8705 * n) + 0))))) ∧
    IsAnswer G ((algorithm2 base two H).eval (cutSize G)) := by
  refine bind_spec (eval_degrees G) (by simp) (ite_spec (fun hD => hbase G ?_) fun hD => ?_)
  · have h := base_case_bound _ G (by simpa)
    rw [secondDeg] at h
    omega
  · obtain ⟨h1, h2, h3⟩ := htwo _ G rfl
    obtain ⟨hF₀, hF₁, hFZ, hans⟩ := cheapest_correct hn (not_le.mp hD) hH h2 h3
    exact bind_spec rfl h1 (recover_step rfl hF₀ (recover_step rfl hF₁
      (recover_step rfl hFZ ⟨le_rfl, hans⟩)))

theorem recoveryCost_le (hn : 3 ≤ n) (m : ℕ) :
    (recoveryCost n (m * n) : ℝ) ≤ (6 * m + 2) * (n * Real.log n) := by
  have h1 := one_le_log hn
  have h2 := clog_le_log (show 2 ≤ n by omega)
  rw [recoveryCost]
  push_cast
  have h3 : (n : ℝ) ≤ n * Real.log n := le_mul_of_one_le_right (by positivity) h1
  have h4 : (Nat.clog 2 n : ℝ) * (m * n) ≤ 3 * Real.log n * (m * n) := by gcongr
  nlinarith

/-- The sentence after **Theorem 1**: `T_sp(n) + O(n log n)` queries. -/
theorem min3_relative : Statement.min3_relative := by
  refine ⟨54000, fun n hn Q ε hH => ?_⟩
  obtain ⟨base, hbase⟩ := (detSolvable_of_minKCut_lt (n := n) (k := 3) (r := 3) (by norm_num) hn
    (by norm_num)).exists_program
  choose two htwo using fun d => (two_singletons n hn d).exists_program
  refine ⟨_, ?_, hH.andThen (fun _ _ => trivial) (algorithm2 base two)
    fun G _ H hGH => algorithm2_spec hn hbase htwo hGH⟩
  have h1 := one_le_log hn
  have h2 := clog_le_log (show 2 ≤ n by omega)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 := recoveryCost_le hn 68
  have h5 := recoveryCost_le hn 8705
  push_cast at h4 h5 ⊢
  have h6 : (n : ℝ) ≤ n * Real.log n := le_mul_of_one_le_right (by positivity) h1
  have h7 : (n : ℝ) * Nat.clog 2 n ≤ n * (3 * Real.log n) := by gcongr
  have h8 : Real.log n ≤ n * Real.log n := le_mul_of_one_le_left (by linarith) (by linarith)
  nlinarith

/-- **Theorem 1** (`thm:min3`). -/
theorem min3 : Statement.min3 := min3_of_relative rsw_sparsifier min3_relative

end ExactKCut
