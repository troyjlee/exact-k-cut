import ExactKCut.FourOrMore
import ExactKCut.Proofs.Communication
import ExactKCut.Proofs.Programs

/-!
# Lemma 24: detecting a triangle

The graph `Γ_t(x, y)` consists of the public matching `aᵢ cᵢ`, Alice's edges `aᵢ bⱼ` for
`(i, j) ∈ x` and Bob's edges `bⱼ cᵢ` for `(i, j) ∈ y`. A triangle needs one edge of each kind, so it
exists if and only if `x` and `y` intersect.
-/

namespace ExactKCut

open Finset CutQueryComplexity CommunicationComplexity MatVecLowerBound
open scoped Classical

variable {t : ℕ}

/-- Alice's edges `aᵢ bⱼ` for `(i, j) ∈ x`. -/
def aliceEdges (x : Pairs t) : SimpleGraph (Fin t ⊕ Fin t ⊕ Fin t) :=
  SimpleGraph.fromRel fun
    | .inl i, .inr (.inl j) => (i, j) ∈ x
    | _, _ => False

/-- Bob's edges `bⱼ cᵢ` for `(i, j) ∈ y`. -/
def bobEdges (y : Pairs t) : SimpleGraph (Fin t ⊕ Fin t ⊕ Fin t) :=
  SimpleGraph.fromRel fun
    | .inr (.inl j), .inr (.inr i) => (i, j) ∈ y
    | _, _ => False

/-- The graph `Γ_t(x, y)` consists of the matching `Γ_t(∅, ∅)` and the edges of both players. -/
theorem triangleGraph_eq (x y : Pairs t) :
    triangleGraph t x y = triangleGraph t ∅ ∅ ⊔ aliceEdges x ⊔ bobEdges y := by
  ext (i | j | i) (i' | j' | i') <;> simp [triangleGraph, aliceEdges, bobEdges]

theorem disjoint_matching_aliceEdges (x : Pairs t) :
    Disjoint (triangleGraph t ∅ ∅) (aliceEdges x) := by
  rw [disjoint_iff_inf_le]
  rintro (i | j | i) (i' | j' | i') <;> simp [triangleGraph, aliceEdges]

theorem disjoint_matching_bobEdges (y : Pairs t) :
    Disjoint (triangleGraph t ∅ ∅) (bobEdges y) := by
  rw [disjoint_iff_inf_le]
  rintro (i | j | i) (i' | j' | i') <;> simp [triangleGraph, bobEdges]

theorem disjoint_aliceEdges_bobEdges (x y : Pairs t) :
    Disjoint (aliceEdges x) (bobEdges y) := by
  rw [disjoint_iff_inf_le]
  rintro (i | j | i) (i' | j' | i') <;> simp [aliceEdges, bobEdges]

/-- `Γ_t(x, y)` is triangle-free if and only if `x` and `y` are disjoint. -/
theorem triangleGraph_cliqueFree_iff (x y : Pairs t) :
    (triangleGraph t x y).CliqueFree 3 ↔ Disjoint x y := by
  rw [Finset.disjoint_left]
  constructor
  · rintro h ⟨i, j⟩ hx hy
    refine h {.inl i, .inr (.inl j), .inr (.inr i)} (SimpleGraph.is3Clique_triple_iff.mpr ?_)
    simp [triangleGraph, hx, hy]
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    rcases a with i | j | i <;> rcases b with i' | j' | i' <;> rcases c with i'' | j'' | i'' <;>
      simp [triangleGraph] at hab hac hbc <;> grind

theorem card_triangleVerts (t : ℕ) : Fintype.card (Fin t ⊕ Fin t ⊕ Fin t) = 3 * t := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

/-- The graphs `Γ_t(x, y)` fit into every set of at least `3t` vertices. -/
theorem exists_embedding {V : Type} [Fintype V] (h : 3 * t ≤ Fintype.card V) :
    Nonempty (Fin t ⊕ Fin t ⊕ Fin t ↪ V) :=
  Function.Embedding.nonempty_of_card_le ((card_triangleVerts t).trans_le h)

/-- If a randomized algorithm with `q` queries and error `1/3` detects a triangle in the graphs
`Γ_t(x, y)`, embedded into a vertex set `V`, then `q` is at least of order `t² / log t`. -/
theorem sq_le_of_triangle {V : Type} [Fintype V] [DecidableEq V] (φ : Fin t ⊕ Fin t ⊕ Fin t ↪ V)
    {𝒢 : SimpleGraph V → Prop} (h𝒢 : ∀ x y, 𝒢 ((triangleGraph t x y).map φ)) {q : ℕ} (ht : 0 < t)
    (h : RandSolvable 𝒢 (fun G (b : Bool) => b = true ↔ ¬G.CliqueFree 3) (1 / 3) q) :
    (t : ℝ) ^ 2 / 144 ≤ q * (4 * bitLen (3 * t)) := by
  have hne : Nonempty (Fin t ⊕ Fin t ⊕ Fin t) := ⟨.inl ⟨0, ht⟩⟩
  refine sq_div_le_of_randSolvable h (by positivity) h𝒢 (fun b => !b) (fun x y b hb => ?_)
    fun T => ?_
  · rw [SimpleGraph.cliqueFree_map_iff, triangleGraph_cliqueFree_iff] at hb
    by_cases hd : Disjoint x y <;> cases b <;> simp_all
  · obtain ⟨π, hd, hπ⟩ := exists_protocol (X := Pairs t) (Y := Pairs t) (.output ())
      (fun _ S => cutSize (triangleGraph t ∅ ∅) {u | φ u ∈ S})
      (a := fun x S => cutSize (aliceEdges x) {u | φ u ∈ S})
      (b := fun y S => cutSize (bobEdges y) {u | φ u ∈ S})
      (fun x S => cutSize_lt _ _) (fun y S => cutSize_lt _ _) T
    refine ⟨π, ?_, fun x y => ?_⟩
    · rw [card_triangleVerts] at hd
      have : π.depth ≤ q * (4 * bitLen (3 * t)) := hd.trans (by simp [Protocol.depth]; ring_nf; rfl)
      exact_mod_cast this
    · rw [hπ]
      congr 1
      funext S
      rw [cutSize_map, triangleGraph_eq x y, cutSize_sup, cutSize_sup]
      · exact disjoint_matching_aliceEdges x
      · exact disjoint_sup_left.mpr
          ⟨disjoint_matching_bobEdges y, disjoint_aliceEdges_bobEdges x y⟩

/-- **Lemma 24** (`lem:triangle-lb`). -/
theorem triangle_lb : Statement.triangle_lb := by
  refine ⟨fun t x y => triangleGraph_cliqueFree_iff x y, ⟨1 / 6912, by norm_num, ?_⟩,
    1 / 86400, by norm_num, 6, ?_⟩
  · intro t ht q h
    have h1 := sq_le_of_triangle (Function.Embedding.refl _)
      (fun x y => ⟨x, y, SimpleGraph.map_id _⟩) (by omega) h
    have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hlog : 0 < Real.log t := Real.log_pos (by linarith)
    -- `3t + 1 ≤ t⁴`
    have h2 : (bitLen (3 * t) : ℝ) ≤ 12 * Real.log t := by
      refine (clog_le_log (show 2 ≤ 3 * t + 1 by omega)).trans ?_
      have : Real.log ((3 * t + 1 : ℕ) : ℝ) ≤ Real.log ((t : ℝ) ^ 4) := by
        refine Real.log_le_log (by positivity) ?_
        push_cast
        nlinarith [pow_le_pow_left₀ (by norm_num) ht' 3]
      rw [Real.log_pow] at this
      push_cast at this ⊢
      linarith
    rw [mul_div_assoc', div_le_iff₀ hlog]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)]
  · intro n hn q h
    obtain ⟨φ⟩ := exists_embedding (t := n / 3) (V := Fin n) (by rw [Fintype.card_fin]; omega)
    have h1 := sq_le_of_triangle φ (fun _ _ => trivial) (by omega) h
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    have h2 : (bitLen (3 * (n / 3)) : ℝ) ≤ 6 * Real.log n := by
      refine (clog_le_log (show 2 ≤ 3 * (n / 3) + 1 by omega)).trans ?_
      have : Real.log ((3 * (n / 3) + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        have : ((3 * (n / 3) + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega)
        nlinarith
      rw [Real.log_pow] at this
      push_cast at this ⊢
      linarith
    -- `n ≤ 5 ⌊n / 3⌋`
    have h3 : (n : ℝ) ≤ 5 * (n / 3 : ℕ) := by exact_mod_cast (show n ≤ 5 * (n / 3) by omega)
    rw [mul_div_assoc', div_le_iff₀ hlog]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q),
      mul_self_le_mul_self (Nat.cast_nonneg n) h3]

end ExactKCut
