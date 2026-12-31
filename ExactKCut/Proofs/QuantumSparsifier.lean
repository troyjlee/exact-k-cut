import ExactKCut.Preliminaries
import ExactKCut.Proofs.Programs
import ExactKCut.Proofs.QuantumRecovery
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Main

/-!
# A quantum cut sparsifier in the adjacency-array model

The paper quotes this from Apers and de Wolf. The library proves such a theorem for a table of
slots. Here the slots are the positions of the adjacency arrays: the position `(v, i)` with the
entry `u` is an edge `{v, u}` of weight one if `v < u`, and blank otherwise. The library's number of
queries is an explicit expression, bounded here by `O(√(mn) log⁶ n)` for accuracy `1/256` and error
`1/poly(n)`.
-/

namespace ExactKCut

open Finset CutQueryComplexity QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper
  QuantumQueryProblems.MinimumCut.Upper.Sparsifier Checks
open scoped Classical

/-! ## From records to a weighted graph -/

theorem crosses_iff {V : Type} [Fintype V] [DecidableEq V] {S : Finset V} {e : Sym2 V} :
    crosses S e = true ↔ ∃ x ∈ S, ∃ y ∈ Sᶜ, e = s(x, y) := by
  induction e with | _ a b
  simp only [crosses, Sym2.lift_mk, bne_iff_ne, ne_eq, decide_eq_decide, mem_compl, Sym2.eq_iff]
  constructor
  · intro h
    by_cases ha : a ∈ S
    · exact ⟨a, ha, b, fun hb => h ⟨fun _ => hb, fun _ => ha⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨b, by tauto, a, ha, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨x, hx, y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto

theorem sum_sum_ite_crosses {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (e : Sym2 V)
    (c : ℝ) : ∑ x ∈ S, ∑ y ∈ Sᶜ, (if e = s(x, y) then c else 0) =
      if crosses S e = true then c else 0 := by
  split_ifs with h
  · obtain ⟨x, hx, y, hy, rfl⟩ := crosses_iff.mp h
    have hy' := mem_compl.mp hy
    rw [sum_eq_single_of_mem x hx, sum_eq_single_of_mem y hy, ite_eq_left rfl]
    · intro b _ hb
      refine ite_eq_right fun h => ?_
      rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
      · exact hb h.symm
      · exact hy' (h ▸ hx)
    · intro a ha hne
      refine sum_eq_zero fun b _ => ite_eq_right fun h => ?_
      rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨-, h⟩
      · exact hne h.symm
      · exact hy' (h ▸ ha)
  · exact sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
      ite_eq_right fun he => h (crosses_iff.mpr ⟨x, hx, y, hy, he⟩)

section slots

variable {n : ℕ} {d : Fin n → ℕ}

/-- The edge at the position `s` with the entry `u`. -/
def slotEdge (s : Slot d) (u : Fin n) : Sym2 (Fin n) := s(s.1, u)

/-- Each edge has weight one at one of its two positions, and weight zero at the other one. -/
noncomputable def slotWeight (s : Slot d) (u : Fin n) : ℝ := if s.1 < u then 1 else 0

/-- The weighted graph described by a set of records. -/
noncomputable def recordGraph (H : Finset (Slot d × Fin n × ℕ)) : WeightedGraph (Fin n) where
  w x y := ∑ h ∈ H, if slotEdge h.1 h.2.1 = s(x, y) then 2 ^ h.2.2 * slotWeight h.1 h.2.1 else 0
  symm x y := by rw [Sym2.eq_swap]
  nonneg x y := sum_nonneg fun h _ => by
    rw [slotWeight]
    split_ifs <;> positivity
  diag x := sum_eq_zero fun h _ => by
    split_ifs with he
    · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [slotWeight, h1, h2]
    · rfl

theorem recordGraph_cut (H : Finset (Slot d × Fin n × ℕ)) (S : Finset (Fin n)) :
    (recordGraph H).cut S = recCut slotEdge slotWeight H S := by
  rw [recCut, sum_filter]
  change ∑ x ∈ S, ∑ y ∈ Sᶜ, ∑ h ∈ H, _ = _
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  exact sum_congr rfl fun h _ => sum_sum_ite_crosses S _ _

theorem ArrayInput.tableCut_eq (I : ArrayInput n d) (S : Finset (Fin n)) :
    tableCut slotEdge slotWeight I.read S = cutSize I.graph S := by
  have h : between I.graph S Sᶜ = edges I.graph ∩ ({e | crosses S e = true} : Finset _) := by
    ext e
    simp only [between, mem_filter, mem_inter, mem_univ, true_and, crosses_iff]
  have h1 (s : Slot d) : s ∈ markedSet (slotMark {e | crosses S e = true}) I.read ↔
      s.1 < I.read s ∧ crosses S (slotEdge s (I.read s)) = true := by
    rw [I.mem_markedSet, mem_filter_univ, slotEdge]
  rw [cutSize, h, ← I.card_markedSet, tableCut, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr ?_ fun s hs => ?_
  · ext s
    rw [h1, mem_filter_univ, slotWeight, and_comm]
    refine and_congr_left fun _ => ?_
    split_ifs with h3 <;> simp [h3]
  · rw [slotWeight, ite_eq_left ((h1 s).mp hs).1, Nat.cast_one]

/-- **A quantum sparsifier** with accuracy `0 < γ ≤ 1`, error `0 < δ ≤ 1` and the library's number
of queries. -/
theorem quantumSolvable_sparsifier (d : Fin n → ℕ) {γ δ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
      (fun I H => IsSparsifier γ I.graph H) δ (sparsBudget (∑ v, d v) n γ δ) := by
  let _ : LinearOrder (Slot d) := LinearOrder.lift' (Fintype.equivFin (Slot d))
    (Fintype.equivFin (Slot d)).injective
  obtain ⟨W, hW, hW', A, hA⟩ := sparsifySlots (V := Fin n) (slotEdge (d := d)) slotWeight hγ hγ1
    hδ hδ1 (id : (Slot d → Fin n) → Slot d → Fin n)
  rw [card_slot, Fintype.card_fin] at hA
  have h : QuantumSolvable (Set.univ : Set (Slot d → Fin n)) id
      (fun x H => IsSlotSparsifier slotEdge slotWeight γ (sparsSize (∑ v, d v) n γ δ) x H) δ
      (sparsBudget (∑ v, d v) n γ δ) := by
    refine ⟨W, hW, hW', A, fun x => (hA x).trans_eq ?_⟩
    rw [successProbOn, successProbOn]
    congr!
  refine h.map recordGraph fun I _ => ⟨I.read, trivial, rfl, fun H hH S => ?_⟩
  obtain ⟨h1, h2⟩ := hH.2.2.2 S
  rw [← recordGraph_cut, I.tableCut_eq] at h1 h2
  refine ⟨?_, h2⟩
  have h3 : (0 : ℝ) ≤ (recordGraph H).cut S := WeightedGraph.cut_nonneg _ _
  rcases hγ1.eq_or_lt with rfl | hγ1
  · simpa using h3
  · nlinarith [mul_nonneg (sq_nonneg γ) h3]

end slots

/-! ## The number of queries -/

/-- If `x ≥ 1` and `log x ≤ p ℓ`, with `ℓ ≥ 1`, then `⌊log₂ ⌈x⌉⌋ + 1 ≤ (2p + 4) ℓ`. Below,
`ℓ = log n`. -/
theorem natLog_ceil_le {x p ℓ : ℝ} (hx : 1 ≤ x) (hℓ : 1 ≤ ℓ) (hp : Real.log x ≤ p * ℓ) :
    ((Nat.log 2 ⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ (2 * p + 4) * ℓ := by
  have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have h2 : (2 : ℝ) ^ Nat.log 2 ⌈x⌉₊ ≤ 2 * x := by
    have h3 : ((2 ^ Nat.log 2 ⌈x⌉₊ : ℕ) : ℝ) ≤ ⌈x⌉₊ :=
      Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    push_cast at h3
    linarith
  have h3 : (Nat.log 2 ⌈x⌉₊ : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_pow, ← Real.log_mul two_ne_zero (by linarith)]
    exact Real.log_le_log (by positivity) h2
  have h4 := Real.log_two_gt_d9
  have h5 := Real.log_two_lt_d9
  have h6 := Real.log_nonneg hx
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌈x⌉₊)]

/-- The parameters of the library's sparsifier are polylogarithmic in `n ≥ 3`, for a table of
`1 ≤ N ≤ n²` slots, accuracy `1/256` and error `δ = 1/poly(n)`. -/
theorem exists_params_le {b : ℝ} (hb : 0 ≤ b) : ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 1 ≤ c₃ ∧
    ∀ (n N : ℕ) (δ : ℝ), 3 ≤ n → 1 ≤ N → N ≤ n ^ 2 → 0 < δ → δ ≤ 1 →
      Real.log (1 / δ) ≤ b * Real.log n →
        (sparsRounds N δ : ℝ) ≤ c₁ * Real.log n ∧ (sparsConf N δ : ℝ) ≤ c₂ * Real.log n ∧
        (sparsForests N n (1 / 256) δ : ℝ) ≤ c₃ * Real.log n ^ 3 ∧
        (packLevels N : ℝ) ≤ 20 * Real.log n ∧ (packAmp (packLevels N) : ℝ) ≤ 54 * Real.log n := by
  obtain ⟨c₁, h₁⟩ : ∃ c₁, c₁ = 2 * (b + 4) + 4 := ⟨_, rfl⟩
  obtain ⟨c₂, h₂⟩ : ∃ c₂, c₂ = 2 * (c₁ + b + 2) + 4 := ⟨_, rfl⟩
  have hc₁ : 0 ≤ c₁ := by linarith
  refine ⟨c₁, c₂, 2 ^ 20 * c₁ ^ 2 * (c₁ + b + 9) + 1, hc₁, by linarith,
    le_add_of_nonneg_left (by positivity), fun n N δ hn hN hNn hδ hδ1 hδb => ?_⟩
  have hℓ := one_le_log hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ' : 1 ≤ 1 / δ := one_le_one_div hδ hδ1
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : Real.log N ≤ 2 * Real.log n := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hNn)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hlog64 : Real.log 64 ≤ 5 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  generalize hℓn : Real.log n = ℓ at *
  -- the rounds
  have hL : (sparsRounds N δ : ℝ) ≤ c₁ * ℓ := by
    rw [h₁]
    refine natLog_ceil_le (x := 4 * N / δ) ?_ hℓ ?_
    · rw [mul_div_assoc, div_eq_mul_one_div]
      nlinarith [one_le_mul_of_one_le_of_one_le hN hδ']
    · rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      linarith
  have hL1 : (1 : ℝ) ≤ sparsRounds N δ := Nat.one_le_cast.mpr (Nat.le_add_left 1 _)
  have hlogL : Real.log (sparsRounds N δ) ≤ c₁ * ℓ := (Real.log_le_self (by linarith)).trans hL
  -- the levels
  have hp : (packLevels N : ℝ) ≤ 20 * ℓ := by
    have h := natLog_ceil_le (x := (64 * N : ℕ)) (p := 8) (ℓ := ℓ)
      (by push_cast; linarith) hℓ (by
        rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity), Nat.cast_ofNat]
        linarith)
    rw [Nat.ceil_natCast] at h
    exact h.trans_eq (by norm_num)
  have hp1 : (1 : ℝ) ≤ packLevels N := Nat.one_le_cast.mpr (Nat.le_add_left 1 _)
  refine ⟨hL, ?_, ?_, hp, ?_⟩
  · rw [h₂]
    refine natLog_ceil_le (x := 4 * sparsRounds N δ / δ) ?_ hℓ ?_
    · rw [mul_div_assoc, div_eq_mul_one_div]
      nlinarith [one_le_mul_of_one_le_of_one_le hL1 hδ']
    · rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      linarith
  · rw [sparsForests]
    generalize (sparsRounds N δ : ℝ) = L at *
    have h0 : 4 * n * (N : ℝ) ^ 2 / (δ / (4 * L)) = 4 * n * (N : ℝ) ^ 2 * (4 * L * (1 / δ)) := by
      field_simp
    have h1 : 4 / (1 / 256 / (2 * L)) ^ 2 = 2 ^ 20 * L ^ 2 := by
      field_simp
      norm_num
    have h2 : Real.log (4 * n * (N : ℝ) ^ 2 * (4 * L * (1 / δ))) ≤ (c₁ + b + 9) * ℓ := by
      rw [Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_pow, hℓn]
      any_goals positivity
      push_cast
      linarith
    have h3 : 0 ≤ Real.log (4 * n * (N : ℝ) ^ 2 * (4 * L * (1 / δ))) := by
      refine Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith) (one_le_pow₀ hN)) (one_le_mul_of_one_le_of_one_le (by linarith) hδ'))
    have h4 : 2 ^ 20 * L ^ 2 ≤ 2 ^ 20 * (c₁ * ℓ) ^ 2 := by gcongr
    rw [h0, h1]
    refine (Nat.ceil_lt_add_one (mul_nonneg (by positivity) h3)).le.trans ((add_le_add
      (mul_le_mul h4 h2 h3 (by positivity)) (one_le_pow₀ (n := 3) hℓ)).trans_eq ?_)
    ring
  · have h := natLog_ceil_le (x := (64 * packLevels N : ℕ)) (p := 25) (ℓ := ℓ)
      (by push_cast; linarith) hℓ (by
        rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity), Nat.cast_ofNat]
        linarith [Real.log_le_self (zero_le_one.trans hp1)])
    rw [Nat.ceil_natCast] at h
    exact h.trans_eq (by norm_num)

/-- The library's budget is `O(√(mn) log⁶ n)`, for `n ≥ 3`, a table of `2 ≤ 2m ≤ n²` slots, accuracy
`1/256` and error `δ = 1/poly(n)`. -/
theorem exists_sparsBudget_le {b : ℝ} (hb : 0 ≤ b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (δ : ℝ), 3 ≤ n →
    1 ≤ m → 2 * m ≤ n ^ 2 → 0 < δ → δ ≤ 1 → Real.log (1 / δ) ≤ b * Real.log n →
      (sparsBudget (2 * m) n (1 / 256) δ : ℝ) ≤ C * (√(m * n) * Real.log n ^ 6) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, h⟩ := exists_params_le hb
  refine ⟨c₁ * (16 * c₂ * 20 * 54 * (8192 * (1 + 8 * (2562 * c₃)))), by positivity,
    fun n m δ hn hm hmn hδ hδ1 hδb => ?_⟩
  obtain ⟨hL, ht, hk, hp, hs⟩ := h n (2 * m) δ hn (by omega) hmn hδ hδ1 hδb
  have hℓ := one_le_log hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  generalize Real.log n = ℓ at *
  have hone : 1 ≤ √(m * n) * ℓ ^ 2 := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hm' hn')) (one_le_pow₀ hℓ)
  have hroot : √(((2 * m : ℕ) : ℝ) * (64 * packLevels (2 * m) *
      (sparsForests (2 * m) n (1 / 256) δ * (n - 1) : ℕ) + 1)) ≤
        2562 * c₃ * (√(m * n) * ℓ ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : ((sparsForests (2 * m) n (1 / 256) δ * (n - 1) : ℕ) : ℝ) ≤ c₃ * ℓ ^ 3 * n := by
      rw [Nat.cast_mul]
      exact mul_le_mul hk (by exact_mod_cast Nat.sub_le n 1) (by positivity) (by positivity)
    have h2 : 1 ≤ c₃ * ℓ ^ 4 * n := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hc₃ (one_le_pow₀ hℓ)) hn'
    calc _ ≤ ((2 * m : ℕ) : ℝ) * (64 * (20 * ℓ) * (c₃ * ℓ ^ 3 * n) + c₃ * ℓ ^ 4 * n) := by gcongr
      _ = 2562 * c₃ * 1 * (m * n * ℓ ^ 4) := by
        push_cast
        ring
      _ ≤ 2562 * c₃ * (2562 * c₃) * (m * n * ℓ ^ 4) := by
        gcongr
        linarith
      _ = (2562 * c₃) ^ 2 * (√(m * n) ^ 2 * ℓ ^ 4) := by
        rw [Real.sq_sqrt (by positivity)]
        ring
      _ = _ := by ring
  have h1 : (16 * sparsConf (2 * m) δ * packLevels (2 * m) * packAmp (packLevels (2 * m)) : ℝ) ≤
      16 * (c₂ * ℓ) * (20 * ℓ) * (54 * ℓ) := by gcongr
  refine (sparsBudget_le _ _ _ _).trans ((mul_le_mul hL (mul_le_mul h1 (mul_le_mul_of_nonneg_left
    (add_le_add hone (mul_le_mul_of_nonneg_left hroot (by norm_num))) (by norm_num))
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  ring

end ExactKCut
