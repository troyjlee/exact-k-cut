import ExactKCut.Proofs.QueryPreservation
import ExactKCut.Proofs.Triangle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quadratic lower bounds from Li's gadget

Lemma 27 and Corollary 28 use the same kind of graph. The base graph of Li's gadget consists of
`Γ_t(x, y)` and public edges, the gadget may be extended by more public edges, and the value `λ_k`
tells whether `x` and `y` are disjoint. If `t` is proportional to the number `n` of vertices, then a
cut-query algorithm for `λ_k` makes `Ω(n² / log n)` queries.
-/

namespace ExactKCut

open Finset CutQueryComplexity CommunicationComplexity MatVecLowerBound Checks
open scoped Classical

/-! ## The players simulate an algorithm on the gadget -/

section map

variable {U V : Type} (φ : U ↪ V)

theorem map_sup (G H : SimpleGraph U) : (G ⊔ H).map φ = G.map φ ⊔ H.map φ := by
  ext u v
  simp only [SimpleGraph.map_adj, SimpleGraph.sup_adj]
  grind

theorem disjoint_map_map {G H : SimpleGraph U} (h : Disjoint G H) :
    Disjoint (G.map φ) (H.map φ) := by
  rw [disjoint_iff_inf_le] at h ⊢
  rintro _ _ ⟨h1, h2⟩
  obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj φ G _ _).mp h1
  exact h ⟨huv, SimpleGraph.map_adj_apply.mp h2⟩

theorem disjoint_map_of_forall {E : SimpleGraph V} (hE : ∀ i j, ¬E.Adj (φ i) (φ j))
    (G : SimpleGraph U) : Disjoint E (G.map φ) := by
  rw [disjoint_iff_inf_le]
  rintro _ _ ⟨h1, h2⟩
  obtain ⟨u, v, -, rfl, rfl⟩ := (SimpleGraph.map_adj φ G _ _).mp h2
  exact hE u v h1

end map

variable {t p M : ℕ}

/-- Alice holds `x` and Bob holds `y`, and no public edge in `E` joins two vertices of `Γ_t(x, y)`.
After a preprocessing the players simulate each cut query to the gadget of `E` and `Γ_t(x, y)` with
`O(log (p + M))` bits. -/
theorem exists_protocol_triangle {q : ℕ} (hpM : p ≤ M) (φ : Fin t ⊕ Fin t ⊕ Fin t ↪ Fin p)
    {E : SimpleGraph (Fin p)} (hE : ∀ i j, ¬E.Adj (φ i) (φ j)) {I O : Type}
    (σ : I → Finset (Fin p ⊕ Fin M)) (f : I → ℕ) (T : DTree I ℕ O q) :
    ∃ π : Protocol (Pairs t) (Pairs t) O,
      (π.depth : ℝ) ≤ 12 * (((p + M : ℕ) + q) * Real.log (p + M : ℕ)) ∧
      ∀ x y, π.run x y =
        T.eval fun i => cutSize (gadget M (E ⊔ (triangleGraph t x y).map φ)) (σ i) + f i := by
  obtain ⟨π, hd, hπ⟩ := exists_protocol_gadget hpM (E ⊔ (triangleGraph t ∅ ∅).map φ) σ f T
  refine ⟨π.comap (fun x => (aliceEdges x).map φ) fun y => (bobEdges y).map φ, ?_, fun x y => ?_⟩
  · rw [Protocol.depth_comap]
    refine hd.trans ?_
    have h1 : (0 : ℝ) ≤ Real.log (p + M : ℕ) := Real.log_natCast_nonneg _
    have h2 : (p : ℝ) * Real.log (p + 1) ≤ (p + M : ℕ) * Real.log (p + M : ℕ) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simpa using mul_nonneg (Nat.cast_nonneg M) (by simpa using h1)
      · have h3 : (p + 1 : ℝ) ≤ (p + M : ℕ) := by exact_mod_cast (by omega : p + 1 ≤ p + M)
        have h4 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) h3)
          (Real.log_nonneg (by linarith)) (by linarith)
    push_cast at h2 ⊢
    linarith
  · rw [Protocol.run_comap, hπ]
    · rw [triangleGraph_eq x y, map_sup, map_sup, ← sup_assoc, ← sup_assoc]
    · exact disjoint_sup_left.mpr ⟨disjoint_map_of_forall φ hE _,
        disjoint_map_map φ (disjoint_matching_aliceEdges x)⟩
    · exact disjoint_sup_left.mpr ⟨disjoint_map_of_forall φ hE _,
        disjoint_map_map φ (disjoint_matching_bobEdges y)⟩
    · exact disjoint_map_map φ (disjoint_aliceEdges_bobEdges x y)

/-- Each cut query to a graph `G i` is answered by one cut query to `H i` and a number that does not
depend on `i`. -/
def Simulates {ι U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : ι → SimpleGraph U) (G : ι → SimpleGraph V) : Prop :=
  ∃ (σ : Finset V → Finset U) (f : Finset V → ℕ),
    ∀ i S, cutSize (G i) S = cutSize (H i) (σ S) + f S

/-! ## Renaming the vertices -/

section equiv

variable {U V : Type} {k : ℕ} (e : U ≃ V)

/-- Rename the vertices of a partition. -/
def KPartition.rename : KPartition U k ≃ KPartition V k where
  toFun P := ⟨P.label ∘ e.symm, P.surj.comp e.symm.surjective⟩
  invFun P := ⟨P.label ∘ e, P.surj.comp e.surjective⟩
  left_inv P := by ext; simp
  right_inv P := by ext; simp

theorem connected_map_equiv {G : SimpleGraph U} : (G.map e).Connected ↔ G.Connected :=
  (SimpleGraph.Iso.map e G).connected_iff.symm

variable [Fintype U] [Fintype V]

theorem part_rename (P : KPartition U k) (i : Fin k) :
    (KPartition.rename e P).part i = (P.part i).map e.toEmbedding := by
  ext v
  rw [KPartition.mem_part, mem_map_equiv, KPartition.mem_part]
  rfl

theorem singletons_rename (P : KPartition U k) :
    (KPartition.rename e P).singletons = P.singletons := by
  ext i
  simp [part_rename]

variable [DecidableEq U] [DecidableEq V]

theorem cutSize_map_equiv (G : SimpleGraph U) (S : Finset V) :
    cutSize (G.map e) S = cutSize G {u | e u ∈ S} :=
  cutSize_map e.toEmbedding G S

theorem cost_rename (G : SimpleGraph U) (P : KPartition U k) :
    cost (G.map e) (KPartition.rename e P) = cost G P := by
  have h : ∑ i, cutSize (G.map e) ((KPartition.rename e P).part i) =
      ∑ i, cutSize G (P.part i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [cutSize_map_equiv, part_rename]
    congr 1
    ext u
    simp
  rw [← two_mul_cost, ← two_mul_cost] at h
  omega

theorem minKCut_map_equiv (G : SimpleGraph U) (k : ℕ) : minKCut (G.map e) k = minKCut G k :=
  ((KPartition.rename e).iInf_congr fun P => cost_rename e G P).symm

end equiv

/-! ## The number of queries -/

/-- The value of an optimal partition is found with `k` more queries, one for each part. -/
theorem RandSolvable.value {V : Type} [Fintype V] [DecidableEq V] {𝒢 : SimpleGraph V → Prop}
    {k q : ℕ} {ε : ℝ} (h : RandSolvable 𝒢 (fun G (P : KPartition V k) => IsMinKCut G P) ε q) :
    RandSolvable 𝒢 (fun G (v : ℕ) => v = minKCut G k) ε (q + k) := by
  refine h.andThen (fun _ h => h)
    (fun P => (tabulate fun i => .ask (P.part i)).map fun a => (∑ i, a i) / 2)
    fun G _ P hP => ⟨by simp, ?_⟩
  rw [Prog.eval_map, eval_tabulate]
  simp only [Prog.eval_ask]
  rw [← two_mul_cost, (isMinKCut_iff G P).mp hP]
  omega

/-- `ln n ≤ δ n` for all large `n`. -/
theorem exists_log_le {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Real.log n ≤ δ * n := by
  have h := (Real.isLittleO_log_id_atTop.def hδ).filter_mono tendsto_natCast_atTop_atTop
  rw [Filter.eventually_map, Filter.eventually_atTop] at h
  obtain ⟨n₀, hn₀⟩ := h
  refine ⟨n₀, fun n hn => (le_abs_self _).trans ?_⟩
  simpa using hn₀ n hn

/-- **The lower bound for a family of graphs.** For every large `n` let there be a gadget as above
with at most `n` vertices and `t ≥ ⌊n / N⌋`, and graphs `G (x, y)` in the class `𝒢` on `n` vertices
whose cut queries are simulated on the gadget. If the value `λ_k(G (x, y))` tells whether `x` and
`y` are disjoint, then exact minimum `k`-cut needs `Ω(n² / log n)` queries on `𝒢`. -/
theorem nearQuadraticLower_of_family {k N n₁ : ℕ} (hN : 0 < N)
    {𝒢 : ∀ n, SimpleGraph (Fin n) → Prop}
    (h : ∀ n, n₁ ≤ n → ∃ (t p M : ℕ) (φ : Fin t ⊕ Fin t ⊕ Fin t ↪ Fin p) (E : SimpleGraph (Fin p))
      (G : Pairs t × Pairs t → SimpleGraph (Fin n)) (D : ℕ → Prop),
      n / N ≤ t ∧ p ≤ M ∧ p + M ≤ n ∧ (∀ i j, ¬E.Adj (φ i) (φ j)) ∧
      Simulates (fun z => gadget M (E ⊔ (triangleGraph t z.1 z.2).map φ)) G ∧
      ∀ z, 𝒢 n (G z) ∧ (D (minKCut (G z) k) ↔ Disjoint z.1 z.2)) :
    NearQuadraticLower k 𝒢 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- `a n²` bits are necessary
  set a : ℝ := 1 / (576 * N ^ 2) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨n₂, hn₂⟩ := exists_log_le (show 0 < a / 48 by positivity)
  refine ⟨a / 24, by positivity, max (max n₁ N) (max n₂ (max k 2)), fun n hn q hq => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1, hnN⟩, hn2, hnk, hn3⟩ := hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  obtain ⟨t, p, M, φ, E, G, D, ht, hpM, hpMn, hE, ⟨σ, f, hσ⟩, hG⟩ := h n hn1
  have key (q' : ℕ) (hq' : RandSolvable (𝒢 n) (fun G (v : ℕ) => v = minKCut G k) (1 / 3) q') :
      a * n ^ 2 ≤ 12 * ((n + q') * Real.log n) := by
    have h1 := sq_div_le_of_randSolvable (c := 12 * ((n + q') * Real.log n)) hq' (by positivity)
      (G := fun x y => G (x, y)) (fun x y => (hG (x, y)).1) (fun v => decide (D v))
      (fun x y v hv => by
        rw [hv]
        exact decide_eq_decide.mpr (hG (x, y)).2)
      fun T => by
        obtain ⟨π, hd, hπ⟩ := exists_protocol_triangle hpM φ hE σ f T
        refine ⟨π, hd.trans ?_, fun x y => ?_⟩
        · have h2 : ((p + M : ℕ) : ℝ) ≤ n := by exact_mod_cast hpMn
          have h3 : Real.log (p + M : ℕ) ≤ Real.log n := by
            rcases Nat.eq_zero_or_pos (p + M) with h0 | h0
            · simpa [h0] using hlog.le
            · exact Real.log_le_log (by exact_mod_cast h0) h2
          gcongr
        · rw [hπ]
          exact congrArg T.eval (funext fun S => (hσ (x, y) S).symm)
    refine le_trans ?_ h1
    -- `n ≤ 2 N ⌊n / N⌋ ≤ 2 N t`
    have h2 : (n : ℝ) ≤ 2 * N * t := by
      have h3 := Nat.div_add_mod n N
      have h4 := Nat.mod_lt n hN
      have h5 : 1 ≤ n / N := (Nat.one_le_div_iff hN).mpr hnN
      have : n ≤ 2 * N * t := by nlinarith [Nat.mul_le_mul_left N ht, Nat.mul_le_mul_left N h5]
      exact_mod_cast this
    have h3 : (n : ℝ) ^ 2 ≤ (2 * N * t) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    rw [ha, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- both kinds of algorithms give the value with at most `q + k` queries
  have h1 : a * n ^ 2 ≤ 12 * ((n + (q + k : ℕ)) * Real.log n) := by
    rcases hq with hq | hq
    · refine (key q hq).trans ?_
      gcongr
      exact Nat.le_add_right q k
    · exact key _ hq.value
  have h2 : Real.log n ≤ a / 48 * n := hn₂ n hn2
  have h3 : (k : ℝ) ≤ n := by exact_mod_cast hnk
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 24 * n by linarith),
    mul_le_mul_of_nonneg_right h3 hlog.le]

end ExactKCut
