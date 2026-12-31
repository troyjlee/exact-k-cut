import ExactKCut.Proofs.Partitions
import ExactKCut.ThreeCut

/-!
# Lemma 10, part 1, and Lemma 11

For every `k` and every accuracy `0 ≤ g < 1`, a minimum `k`-cut of `G` is a candidate, and a
candidate costs at most `((1 + g) / (1 - g))² λ_k(G)`. The additive bound `λ₃(G) + D / 8` of
Lemma 11 is special to `k = 3` and to the constants of the paper: it also uses `λ₃(G) ≤ 2 D`.
-/

set_option linter.unusedSectionVars false

namespace ExactKCut

open Finset CutQueryComplexity Checks
open scoped Classical

/-- **Lemma 10, part 1** (`lem:base-case`): the first conjunct of `Statement.base_case`. -/
theorem base_case_bound :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
      minKCut G 3 ≤ nthDeg (deg G) 1 + secondDeg G ∧
      nthDeg (deg G) 1 + secondDeg G ≤ 2 * secondDeg G := by
  intro V _ _ G hn
  obtain ⟨h1, h1'⟩ := nthDeg_spec (deg G) (j := 1) le_rfl (by omega)
  obtain ⟨-, h2⟩ := nthDeg_spec (deg G) (j := 2) one_le_two (by omega)
  obtain ⟨u, hu⟩ := card_pos.mp h1'
  obtain ⟨v, hv, hvu⟩ := exists_mem_ne h2 u
  rw [mem_filter_univ] at hu hv
  change deg G v ≤ secondDeg G at hv
  constructor
  · have hS : #{u, v} = 2 := card_pair hvu.symm
    have hne : ({u, v} : Finset V)ᶜ.Nonempty := by
      rw [← card_pos, card_compl, hS]
      omega
    have h3 : minKCut G 3 ≤ _ := minKCut_le_sum_deg G hS hne
    rw [sum_pair hvu.symm] at h3
    omega
  · have h3 : v ∉ ({v | deg G v < nthDeg (deg G) 1} : Finset V) := by
      rw [card_eq_zero.mp (Nat.lt_one_iff.mp h1)]
      exact notMem_empty v
    rw [mem_filter_univ] at h3
    omega

/-- `base_case_bound` is exactly the first half of Lemma 10; the second half is an algorithm. -/
example (h : Statement.base_case) : Statement.base_case := ⟨base_case_bound, h.2⟩

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {H : WeightedGraph V}

/-- A sparsifier preserves the cost of every partition, up to the same factor. -/
theorem IsSparsifier.cost_bounds {g : ℝ} (h : IsSparsifier g G H) (P : KPartition V k) :
    (1 - g) * cost G P ≤ wcost H P ∧ wcost H P ≤ (1 + g) * cost G P := by
  have h1 := two_mul_wcost H P
  have h2 : (2 * cost G P : ℝ) = ∑ i, (cutSize G (P.part i) : ℝ) := by
    exact_mod_cast two_mul_cost G P
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => (h (P.part i)).1
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => (h (P.part i)).2
  rw [← mul_sum, ← h2, ← h1] at h3 h4
  constructor <;> linarith

theorem wMinKCut_le (H : WeightedGraph V) (P : KPartition V k) : wMinKCut H k ≤ wcost H P :=
  ciInf_le (Set.finite_range _).bddBelow P

theorem exists_wcost_eq (H : WeightedGraph V) [Nonempty (KPartition V k)] :
    ∃ P : KPartition V k, wcost H P = wMinKCut H k := by
  obtain ⟨P, hP⟩ := Finite.exists_min (wcost H (k := k))
  exact ⟨P, le_antisymm (le_ciInf hP) (wMinKCut_le H P)⟩

/-- Every minimum `k`-cut of `G` is a candidate. -/
theorem IsSparsifier.mem_candidateFamily {g : ℝ} (hg : 0 ≤ g) (hg' : g < 1)
    (h : IsSparsifier g G H) {P : KPartition V k} (hP : IsMinKCut G P) :
    P ∈ candidateFamily H k ((1 + g) / (1 - g)) := by
  have : Nonempty (KPartition V k) := ⟨P⟩
  obtain ⟨Q, hQ⟩ := exists_wcost_eq H (k := k)
  have h1 : (cost G P : ℝ) ≤ cost G Q := by exact_mod_cast hP Q
  rw [candidateFamily, mem_filter_univ, ← hQ, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  calc wcost H P * (1 - g) ≤ (1 + g) * cost G P * (1 - g) := by
        gcongr
        exact (h.cost_bounds P).2
    _ ≤ (1 + g) * cost G Q * (1 - g) := by gcongr
    _ = (1 + g) * ((1 - g) * cost G Q) := by ring
    _ ≤ (1 + g) * wcost H Q := by
        gcongr
        exact (h.cost_bounds Q).1

/-- A candidate costs at most `((1 + g) / (1 - g))²` times the optimum of `G`. -/
theorem IsSparsifier.cost_le {g : ℝ} (hg : 0 ≤ g) (hg' : g < 1) (h : IsSparsifier g G H)
    {P : KPartition V k} (hP : P ∈ candidateFamily H k ((1 + g) / (1 - g))) :
    (cost G P : ℝ) ≤ ((1 + g) / (1 - g)) ^ 2 * minKCut G k := by
  have : Nonempty (KPartition V k) := ⟨P⟩
  obtain ⟨Q, -, hQ⟩ := exists_isMinKCut G (k := k)
  rw [candidateFamily, mem_filter_univ] at hP
  have h1 : 0 < 1 - g := by linarith
  calc (cost G P : ℝ) ≤ wcost H P / (1 - g) := by
        rw [le_div_iff₀ h1, mul_comm]
        exact (h.cost_bounds P).1
    _ ≤ (1 + g) / (1 - g) * ((1 + g) * cost G Q) / (1 - g) := by
        gcongr
        refine hP.trans ?_
        gcongr
        exact (wMinKCut_le H Q).trans (h.cost_bounds Q).2
    _ = ((1 + g) / (1 - g)) ^ 2 * minKCut G k := by
        rw [hQ]
        ring

theorem τ_eq : τ = (1 + γ) / (1 - γ) := by norm_num [τ, γ]

theorem minKCut_le_two_mul_secondDeg (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) :
    (minKCut G 3 : ℝ) ≤ 2 * secondDeg G := by
  obtain ⟨h, h'⟩ := base_case_bound V G hn
  exact_mod_cast h.trans h'

/-- **Lemma 11** (`lem:candidates`). -/
theorem candidates : Statement.candidates := by
  intro V _ _ G H hn hH
  have hγ : 0 ≤ γ ∧ γ < 1 := by norm_num [γ]
  rw [τ_eq]
  refine ⟨fun P hP => hH.mem_candidateFamily hγ.1 hγ.2 hP, fun hD P hP => ?_⟩
  have h1 := hH.cost_le hγ.1 hγ.2 hP
  have h2 := minKCut_le_two_mul_secondDeg G hn
  have h3 : (1 : ℝ) ≤ secondDeg G := by exact_mod_cast hD
  have h4 : ((1 + γ) / (1 - γ)) ^ 2 = 1 + 1024 / 65025 := by norm_num [γ]
  rw [h4] at h1
  linarith

end ExactKCut
