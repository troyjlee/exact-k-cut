import ExactKCut.Proofs.MinThreeCut
import ExactKCut.Proofs.QuantumSparsifier
import ExactKCut.Quantum

/-!
# Theorem 2: minimum 3-cut with `Õ(√(mn))` quantum queries

Algorithm 2 with quantum subroutines. If the degrees are supplied, it finds a sparsifier, a cheapest
partition with two singleton parts, the edges in the three pair sets of Algorithm 2, and last the
crossing edges of the minimum 3-cut. If the degrees are charged, it first reads all of them.

Some details differ from the paper, and none changes the bounds. If `D = 1`, the paper finds the
components of the graph; here, for `D ≤ 1`, every candidate of the sparsifier is already a minimum
3-cut. All recoveries have the same cap `8705 n`. If a recovery reports an overflow, the paper's
Algorithm 2 returns the cheapest partition with two singleton parts; here the recovered set counts
as empty, and the algorithm goes on. The output does not matter then: if the sparsifier and all
steps so far are correct, no set exceeds the cap, and there is no overflow. The value is the number
of crossing edges. And if the degrees are charged, two queries simulate one query to the arrays,
because the answers of the two oracles have different types.
-/

namespace ExactKCut

open Finset CutQueryComplexity QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper
  QuantumQueryProblems.MinimumCut.Upper.Sparsifier Checks
open scoped Classical

/-! ## The inputs -/

namespace ArrayInput

variable {n : ℕ} {d : Fin n → ℕ}

theorem degree_le (I : ArrayInput n d) (v : Fin n) : d v ≤ n := by
  simpa using Fintype.card_le_of_injective _ (I.nbr_injective v)

theorem sum_degree_le (I : ArrayInput n d) : ∑ v, d v ≤ n ^ 2 := by
  simpa [sq] using sum_le_card_nsmul univ d n fun v _ => I.degree_le v

theorem minKCut_le (I : ArrayInput n d) (hn : 3 ≤ n) : minKCut I.graph 3 ≤ 2 * n := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 2)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hne : Sᶜ.Nonempty := by
    rw [← card_pos, card_compl, hS, Fintype.card_fin]
    omega
  have h := sum_le_card_nsmul S (deg I.graph) n fun v _ => by
    rw [deg_graph]
    exact I.degree_le v
  rw [hS, smul_eq_mul] at h
  exact (minKCut_le_sum_deg I.graph hS hne).trans h

theorem read_injective : Function.Injective (read : ArrayInput n d → Slot d → Fin n) := by
  rintro ⟨G, f, hf, h⟩ ⟨G', f', hf', h'⟩ hread
  obtain rfl : f = f' := funext fun v => funext fun i => congrFun hread ⟨v, i⟩
  obtain rfl : G = G' := by
    ext v u
    rw [h, h']
  rfl

/-- The degree of `v`, from the answer to a degree probe. -/
theorem val_ofNat_degree (I : ArrayInput n d) (v : Fin n) : (Fin.ofNat (n + 1) (d v)).val = d v :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (I.degree_le v))

theorem readCharged_injective :
    Function.Injective fun I : Σ d : Fin n → ℕ, ArrayInput n d => I.2.readCharged := by
  rintro ⟨d, I⟩ ⟨d', I'⟩ h
  obtain rfl : d = d' := by
    funext v
    have h1 := congrArg Fin.val (Sum.inl_injective (congrFun h (.inl v)))
    rwa [I.val_ofNat_degree, I'.val_ofNat_degree] at h1
  congr 1
  refine read_injective (funext fun ⟨v, i⟩ => ?_)
  have h1 := Sum.inr_injective (congrFun h (.inr (v, ⟨i, i.2.trans_le (I.degree_le v)⟩)))
  simpa [read] using h1

end ArrayInput

/-- The oracle determines the input, so there are finitely many inputs. -/
instance {n : ℕ} {d : Fin n → ℕ} : Finite (ArrayInput n d) :=
  .of_injective _ ArrayInput.read_injective

instance {n : ℕ} : Finite (Σ d : Fin n → ℕ, ArrayInput n d) :=
  .of_injective _ ArrayInput.readCharged_injective

/-! ## Supplied degrees -/

section supplied

variable {n m s : ℕ} {d : Fin n → ℕ}

/-- The number of queries of each step after the sparsifier. -/
noncomputable def stepBudget (n m s : ℕ) : ℕ := 4 * s * enumBudget (2 * m) (8705 * n)

/-- Lemma 19 on inputs with at most `8705 n` edges in `Q`, with error `2^{-s}`. The algorithm
returns `∅` if the recovery reports an overflow, which is an error on these inputs. -/
theorem quantumSolvable_edges (hd : ∑ v, d v = 2 * m) (hs : 1 ≤ s) {𝒳 : Set (ArrayInput n d)}
    (Q : Finset (Sym2 (Fin n))) (hQ : ∀ I ∈ 𝒳, #(edges I.graph ∩ Q) ≤ 8705 * n) :
    QuantumSolvable 𝒳 ArrayInput.read (fun I F => F = edges I.graph ∩ Q) ((1 / 2) ^ s)
      (stepBudget n m s) :=
  (quantumSolvable_recover hd Q (8705 * n) hs).map (·.getD ∅) fun I hI => ⟨I, trivial, rfl, by
    rintro _ rfl
    rw [ite_eq_left (hQ I hI), Option.getD_some]⟩

/-- **Lemma 12** with quantum search, with error `2^{-s}`. -/
theorem quantumSolvable_two_singletons (hn : 3 ≤ n) (hm : 1 ≤ m) (hd : ∑ v, d v = 2 * m)
    (hs : 1 ≤ s) :
    QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
      (fun I (o : KPartition (Fin n) 3 × ℕ) => IsBestTwoSingleton I.graph o.1 ∧
        o.2 = cost I.graph o.1) ((1 / 2) ^ s) (stepBudget n m s) := by
  obtain ⟨u₀, v₀, out, -, -, -, hout⟩ := exists_best_of_search (V := Fin n) (by simpa) d
  let Q : Finset (Sym2 (Fin n)) := {e | ∃ x y, e = s(x, y) ∧ d x + d y = d u₀ + d v₀}
  have hQ (x y : Fin n) : s(x, y) ∈ Q ↔ d x + d y = d u₀ + d v₀ := by
    rw [mem_filter_univ]
    constructor
    · rintro ⟨a, b, he, h⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · exact fun h => ⟨x, y, rfl, h⟩
  refine ((quantumSolvable_search hd hm Q hs).map out fun I _ => ⟨I, trivial, rfl, fun o ho =>
    hout I.graph o (deg_graph I) ?_⟩).mono le_rfl ?_
  · simpa only [hQ] using ho
  · refine Nat.mul_le_mul_left _ (Nat.floor_le_floor ?_)
    gcongr
    exact Nat.zero_le _

/-- **Algorithm 2** with quantum subroutines, for `D ≥ 2` and the inputs for which `H` is a
sparsifier: the search and three recoveries, each with error `2^{-s}`. -/
theorem quantumSolvable_algorithm2 (hn : 3 ≤ n) (hm : 1 ≤ m) (hd : ∑ v, d v = 2 * m) (hs : 1 ≤ s)
    (hD : 2 ≤ nthDeg d 2) (H : WeightedGraph (Fin n)) :
    QuantumSolvable {I : ArrayInput n d | IsSparsifier γ I.graph H} ArrayInput.read
      (fun I => IsAnswer (k := 3) I.graph) (4 * (1 / 2) ^ s) (4 * stepBudget n m s) := by
  have hε : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have key (I : ArrayInput n d) (hH : IsSparsifier γ I.graph H) (best : KPartition (Fin n) 3 × ℕ)
      (h : IsBestTwoSingleton I.graph best.1 ∧ best.2 = cost I.graph best.1) :=
    cheapest_correct (H := H) hn (by rwa [deg_graph]) hH h.1 h.2
  simp only [deg_graph] at key
  refine (((quantumSolvable_two_singletons hn hm hd hs).subset (Set.subset_univ _)).bind
    (ε₂ := 3 * (1 / 2) ^ s) (q₂ := 3 * stepBudget n m s) (by positivity)
    fun best => ?_).mono (by linarith) (by omega)
  refine ((quantumSolvable_edges hd hs (pairs₀ H d) ?_).bind (ε₂ := 2 * (1 / 2) ^ s)
    (q₂ := 2 * stepBudget n m s) (by positivity) fun F₀ => ?_).mono (by linarith) (by omega)
  · rintro I ⟨hH, hbest⟩
    have := (key I hH best hbest).1
    omega
  refine ((quantumSolvable_edges hd hs (pairs₁ H d) ?_).bind (ε₂ := (1 / 2) ^ s)
    (q₂ := stepBudget n m s) (by positivity) fun F₁ => ?_).mono (by linarith) (by omega)
  · rintro I ⟨⟨hH, hbest⟩, -⟩
    have := (key I hH best hbest).2.1
    omega
  refine (quantumSolvable_edges hd hs (pairsZ d F₀ F₁) ?_).map (cheapest H d best F₀ F₁)
    fun I hI => ⟨I, hI, rfl, ?_⟩
  · rintro I ⟨⟨⟨hH, hbest⟩, rfl⟩, rfl⟩
    exact (key I hH best hbest).2.2.1
  · obtain ⟨⟨⟨hH, hbest⟩, rfl⟩, rfl⟩ := hI
    rintro _ rfl
    exact (key I hH best hbest).2.2.2

/-- If `D ≤ 1`, and there are at least three vertices, then every candidate of a sparsifier is a
minimum 3-cut: its cost is less than `λ₃(G) + 1`. -/
theorem isMinKCut_of_candidate {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {H : WeightedGraph V} (hn : 3 ≤ Fintype.card V) (hD : secondDeg G ≤ 1)
    (hH : IsSparsifier γ G H) {P : KPartition V 3} (hP : P ∈ candidateFamily H 3 τ) :
    IsMinKCut G P := by
  rw [τ_eq] at hP
  have h1 := hH.cost_le (by norm_num [γ]) (by norm_num [γ]) hP
  have h2 := minKCut_le_two_mul_secondDeg G hn
  have h3 : (secondDeg G : ℝ) ≤ 1 := by exact_mod_cast hD
  have h4 : ((1 + γ) / (1 - γ)) ^ 2 = 1 + 1024 / 65025 := by norm_num [γ]
  rw [h4] at h1
  have h5 : (cost G P : ℝ) < minKCut G 3 + 1 := by linarith
  have h6 : cost G P < minKCut G 3 + 1 := by exact_mod_cast h5
  exact (isMinKCut_iff G P).mpr (le_antisymm (by omega) (minKCut_le G P))

/-- A minimum 3-cut, for the inputs for which `H` is a sparsifier. No queries are needed if
`D ≤ 1`. -/
theorem quantumSolvable_of_sparsifier (hn : 3 ≤ n) (hm : 1 ≤ m) (hd : ∑ v, d v = 2 * m)
    (hs : 1 ≤ s) (H : WeightedGraph (Fin n)) :
    QuantumSolvable {I : ArrayInput n d | IsSparsifier γ I.graph H} ArrayInput.read
      (fun I => IsMinKCut (k := 3) I.graph) (4 * (1 / 2) ^ s) (4 * stepBudget n m s) := by
  rcases le_or_gt (nthDeg d 2) 1 with hD | hD
  · have : Nonempty (KPartition (Fin n) 3) :=
      (nonempty_kPartition_iff (by norm_num)).mpr (by simpa)
    obtain ⟨P, hP⟩ := exists_wcost_eq H (k := 3)
    refine quantumSolvable_pure P (fun I hI => isMinKCut_of_candidate (by simpa) ?_ hI ?_)
      (by positivity) _
    · rwa [secondDeg, deg_graph]
    · have h1 := two_mul_wcost H P
      have h2 : 0 ≤ ∑ i, H.cut (P.part i) := sum_nonneg fun i _ => H.cut_nonneg _
      rw [candidateFamily, mem_filter_univ, ← hP, τ]
      linarith
  · exact (quantumSolvable_algorithm2 hn hm hd hs hD H).map Prod.fst
      fun I hI => ⟨I, hI, rfl, fun _ h => h.1⟩

/-- **Theorem 2, supplied degrees**, with explicit numbers, for graphs with an edge: the sparsifier
with error `δ`, and five steps with error `2^{-s}`. -/
theorem quantumSolvable_min3 (hn : 3 ≤ n) (hm : 1 ≤ m) (hd : ∑ v, d v = 2 * m) (hs : 1 ≤ s)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
      (fun I => IsAnswerWithEdges (k := 3) I.graph) (δ + 5 * (1 / 2) ^ s)
      (sparsBudget (2 * m) n (1 / 256) δ + 5 * stepBudget n m s) := by
  have h := quantumSolvable_sparsifier d (γ := γ) (by norm_num [γ]) (by norm_num [γ]) hδ hδ1
  rw [hd] at h
  refine h.bind (by positivity) fun H => ?_
  refine (((quantumSolvable_of_sparsifier hn hm hd hs H).subset fun I hI => hI.2).bind
    (ε₂ := (1 / 2) ^ s) (q₂ := stepBudget n m s) (by positivity) fun P => ?_).mono (by linarith)
      (by omega)
  refine (quantumSolvable_edges hd hs P.separated ?_).map (fun F => ((P, #F), F))
    fun I hI => ⟨I, hI, rfl, ?_⟩
  · rintro I ⟨-, hP⟩
    have := I.minKCut_le hn
    change cost I.graph P ≤ _
    rw [(isMinKCut_iff _ _).mp hP]
    omega
  · rintro _ rfl
    exact ⟨⟨hI.2, (isMinKCut_iff _ _).mp hI.2⟩, rfl⟩

end supplied

/-! ## The number of queries -/

theorem stepBudget_le {n m s : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (stepBudget n m s : ℝ) ≤ 52363264 * s * √(m * n) := by
  have h1 := enumBudget_le (L := 8705 * n) hm (by omega)
  have h2 : √(m * (8705 * n : ℕ)) ≤ 94 * √(m * n) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n)]
  rw [stepBudget]
  push_cast
  calc 4 * (s : ℝ) * enumBudget (2 * m) (8705 * n)
      ≤ 4 * s * (139264 * (94 * √(m * n))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

/-- **Theorem 2, supplied degrees.** -/
theorem min3_supplied {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n → ∀ (m : ℕ)
    (d : Fin n → ℕ), ∑ v, d v = 2 * m →
      ∃ q : ℕ, (q : ℝ) ≤ C * √(m * n) * Real.log n ^ 6 ∧
        QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
          (fun I => IsAnswerWithEdges (k := 3) I.graph) ((n : ℝ) ^ (-c)) q := by
  obtain ⟨C, hC, hbudget⟩ := exists_sparsBudget_le (b := c + 2) (by linarith)
  refine ⟨C + 5 * (52363264 * (4 * (c + 2))), by positivity, fun n hn m d hd => ?_⟩
  have : Nonempty (KPartition (Fin n) 3) := (nonempty_kPartition_iff (by norm_num)).mpr (by simpa)
  obtain ⟨P₀⟩ := this
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hε : (0 : ℝ) ≤ (n : ℝ) ^ (-c) := by positivity
  have hℓ := one_le_log hn
  -- the trivial cases: no edges, and no inputs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, by simp, quantumSolvable_pure ((P₀, 0), ∅) (fun I _ => ?_) hε 0⟩
    have h1 := I.sum_eq
    rw [hd, mul_zero, eq_comm, mul_eq_zero, card_eq_zero, or_iff_right two_ne_zero] at h1
    have h2 : crossing I.graph P₀ = ∅ := by rw [crossing, h1, empty_inter]
    have h3 : cost I.graph P₀ = 0 := by rw [cost, h2, card_empty]
    have h4 := minKCut_le I.graph P₀
    exact ⟨⟨(isMinKCut_iff _ _).mpr (by dsimp only; omega), by dsimp only; omega⟩, h2.symm⟩
  rcases isEmpty_or_nonempty (ArrayInput n d) with hempty | ⟨⟨I₀⟩⟩
  · exact ⟨0, by simp; positivity,
      quantumSolvable_pure ((P₀, 0), ∅) (fun I _ => hempty.elim I) hε 0⟩
  -- the error of each step
  obtain ⟨δ, hδn⟩ : ∃ δ : ℝ, δ = (n : ℝ) ^ (-(c + 2)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδn]
    positivity
  have hδ' : 9 * δ ≤ (n : ℝ) ^ (-c) := by
    rw [show -c = -(c + 2) + 2 by ring, Real.rpow_add hn0, Real.rpow_two, ← hδn]
    have h1 : (9 : ℝ) ≤ n ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h1 hδ.le]
  have hδ1 : δ < 1 / 2 := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (x := n) (z := -c) (by linarith) (by linarith)]
  have hlog : Real.log (1 / δ) = (c + 2) * Real.log n := by
    rw [hδn, one_div, Real.log_inv, Real.log_rpow hn0]
    ring
  obtain ⟨s, hs, hsδ, hs'⟩ := exists_two_pow_le hδ hδ1
  rw [hlog] at hs'
  refine ⟨_, ?_, (quantumSolvable_min3 hn hm hd hs hδ (by linarith)).mono (by linarith) le_rfl⟩
  have h1 := hbudget n m δ hn hm (hd ▸ I₀.sum_degree_le) hδ (by linarith) hlog.le
  have h2 := stepBudget_le (n := n) (s := s) (by omega) hm
  have h3 : √(m * n) * Real.log n ≤ √(m * n) * Real.log n ^ 6 := by
    gcongr
    exact le_self_pow₀ hℓ (by norm_num)
  push_cast
  calc _ ≤ C * (√(m * n) * Real.log n ^ 6) +
        5 * (52363264 * (4 * ((c + 2) * Real.log n)) * √(m * n)) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = C * (√(m * n) * Real.log n ^ 6) +
        5 * (52363264 * (4 * (c + 2))) * (√(m * n) * Real.log n) := by ring
    _ ≤ C * (√(m * n) * Real.log n ^ 6) +
        5 * (52363264 * (4 * (c + 2))) * (√(m * n) * Real.log n ^ 6) := by gcongr
    _ = _ := by ring

/-! ## Charged degrees -/

section charged

variable {n : ℕ} {O : Type} {S : (Σ d : Fin n → ℕ, ArrayInput n d) → O → Prop} {ε : ℝ} {q : ℕ}

/-- If all degrees are known, two queries to the oracle with charged degrees simulate one query to
the oracle with supplied degrees. -/
theorem QuantumSolvable.charge {d : Fin n → ℕ}
    (h : QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
      (fun I o => S ⟨d, I⟩ o) ε q) :
    QuantumSolvable {I : Σ d, ArrayInput n d | I.1 = d} (fun I => I.2.readCharged) S ε (2 * q) := by
  refine QuantumSolvable.simulate (κ := Slot d) (τ := Fin n)
    (fun s => .inr (s.1, if h : (s.2 : ℕ) < n then ⟨s.2, h⟩ else s.1))
    (fun s a => a.elim (fun _ => s.1) (·.getD s.1)) (h.map id ?_)
  rintro ⟨d', I⟩ rfl
  refine ⟨I, trivial, funext fun s => ?_, fun _ h => h⟩
  have hs : (s.2 : ℕ) < n := s.2.2.trans_le (I.degree_le s.1)
  simp [ArrayInput.readCharged, ArrayInput.read, hs]

end charged

/-- **Theorem 2** (`thm:min3-quantum`). -/
theorem min3_quantum : Statement.min3_quantum := by
  intro c hc
  obtain ⟨C, hC, h⟩ := min3_supplied hc
  refine ⟨2 + 2 * C, 6, fun n hn m => ⟨fun d hd => ?_, ?_⟩⟩
  · obtain ⟨q, hq, hsol⟩ := h n hn m d hd
    refine ⟨q, hq.trans ?_, hsol⟩
    have := one_le_log hn
    gcongr
    linarith
  have : Nonempty (KPartition (Fin n) 3) := (nonempty_kPartition_iff (by norm_num)).mpr (by simpa)
  obtain ⟨P₀⟩ := this
  have hℓ := one_le_pow₀ (n := 6) (one_le_log hn)
  set B := ⌊C * √(m * n) * Real.log n ^ 6⌋₊
  refine ⟨n + 2 * B, ?_, ?_⟩
  · -- the number of queries
    have h1 : (B : ℝ) ≤ C * √(m * n) * Real.log n ^ 6 := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ≤ n * Real.log n ^ 6 := le_mul_of_one_le_right (by positivity) hℓ
    have h3 : 0 ≤ C * n * Real.log n ^ 6 := by positivity
    have h4 : 0 ≤ √(m * n) * Real.log n ^ 6 := by positivity
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · -- read all degrees, and run the algorithm for them
    have h1 := quantumSolvable_reads (𝒳 := {I : Σ d, ArrayInput n d | ∑ v, I.1 v ≤ 2 * m})
      (read := fun I => I.2.readCharged) (Sum.inl : Fin n → Fin n ⊕ Fin n × Fin n)
    rw [Fintype.card_fin] at h1
    refine (h1.bind (ε₂ := (n : ℝ) ^ (-c)) (q₂ := 2 * B) (by positivity) fun o => ?_).mono
      (zero_add _).le le_rfl
    rcases Set.eq_empty_or_nonempty {I ∈ {I : Σ d, ArrayInput n d | ∑ v, I.1 v ≤ 2 * m} |
      o = fun v => I.2.readCharged (.inl v)} with he | ⟨⟨d, I₀⟩, hm, rfl⟩
    · rw [he]
      exact quantumSolvable_pure ((P₀, 0), ∅) (fun I hI => hI.elim) (by positivity) _
    · have hd := I₀.sum_eq
      obtain ⟨q, hq, hsol⟩ := h n hn _ d hd
      refine ((QuantumSolvable.charge
        (S := fun I => IsAnswerWithEdges (k := 3) I.2.graph) hsol).subset ?_).mono le_rfl ?_
      · rintro ⟨d', I⟩ ⟨-, hI⟩
        funext v
        have h2 := congrArg Fin.val (Sum.inl_injective (congrFun hI v))
        rw [I.val_ofNat_degree, I₀.val_ofNat_degree] at h2
        exact h2.symm
      · have h2 : #(edges I₀.graph) ≤ m := by
          change ∑ v, d v ≤ 2 * m at hm
          omega
        refine Nat.mul_le_mul_left 2 (Nat.le_floor (hq.trans ?_))
        gcongr

end ExactKCut
