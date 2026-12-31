import ExactKCut.Proofs.Counting
import ExactKCut.Proofs.QuantumPrograms
import QuantumQueryProblems.MinimumCut.Upper.Enumeration

/-!
# Lemma 19: recovering the edges in a set of pairs, and searching for one

Each edge occurs at two positions of the adjacency arrays. It is marked at one of them, the one in
the array of its smaller endpoint. Lemma 19 is the library's enumeration of the marked positions.

To search for one marked position, scan all of them, predict each time that the position is not
marked, and stop at the first one that is. At most one prediction is wrong, so the library turns
this scan into a quantum algorithm with `O(√m)` queries.
-/

namespace ExactKCut

open Finset QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper Checks
open scoped Classical

/-! ## Marked positions -/

section marked

variable {n : ℕ} {d : Fin n → ℕ}

/-- The position `s = (v, i)` with the entry `u` is marked if `v < u` and `{v, u}` lies in `Q`. -/
noncomputable def slotMark (Q : Finset (Sym2 (Fin n))) (s : Slot d) (u : Fin n) : Bool :=
  decide (s.1 < u ∧ s(s.1, u) ∈ Q)

namespace ArrayInput

variable (I : ArrayInput n d) (Q : Finset (Sym2 (Fin n)))

theorem mem_markedSet {s : Slot d} :
    s ∈ markedSet (slotMark Q) I.read ↔ s.1 < I.read s ∧ s(s.1, I.read s) ∈ Q := by
  rw [markedSet, mem_filter, slotMark, decide_eq_true_eq]
  exact and_iff_right (mem_univ s)

theorem injOn_markedSet :
    Set.InjOn (fun s => s(s.1, I.read s)) (markedSet (slotMark Q) I.read : Set (Slot d)) := by
  rintro ⟨v, i⟩ hs ⟨w, j⟩ ht h
  have h1 : v < I.nbr v i := ((I.mem_markedSet Q).mp hs).1
  have h2 : w < I.nbr w j := ((I.mem_markedSet Q).mp ht).1
  obtain ⟨rfl, h⟩ | ⟨h, h'⟩ : v = w ∧ I.nbr v i = I.nbr w j ∨ v = I.nbr w j ∧ I.nbr v i = w :=
    Sym2.eq_iff.mp h
  · rw [I.nbr_injective v h]
  · omega

/-- The marked positions correspond to the edges in `Q`. -/
theorem image_markedSet :
    (markedSet (slotMark Q) I.read).image (fun s => s(s.1, I.read s)) = edges I.graph ∩ Q := by
  ext e
  rw [mem_image, mem_inter]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨mem_edges.mpr ((I.adj_iff _ _).mpr ⟨s.2, rfl⟩), ((I.mem_markedSet Q).mp hs).2⟩
  · rintro ⟨he, hQ⟩
    have key {a b : Fin n} (hab : I.graph.Adj a b) (hlt : a < b) (hQ : s(a, b) ∈ Q) :
        ∃ s ∈ markedSet (slotMark Q) I.read, s(s.1, I.read s) = s(a, b) := by
      obtain ⟨i, rfl⟩ := (I.adj_iff a b).mp hab
      exact ⟨⟨a, i⟩, (I.mem_markedSet Q).mpr ⟨hlt, hQ⟩, rfl⟩
    induction e with | _ a b
    have hab := mem_edges.mp he
    rcases lt_or_gt_of_ne hab.ne with h | h
    · exact key hab h hQ
    · rw [Sym2.eq_swap] at hQ ⊢
      exact key hab.symm h hQ

theorem card_markedSet : #(markedSet (slotMark Q) I.read) = #(edges I.graph ∩ Q) := by
  rw [← I.image_markedSet Q, card_image_of_injOn (I.injOn_markedSet Q)]

/-- The degrees add up to twice the number of edges. -/
theorem sum_eq : ∑ v, d v = 2 * #(edges I.graph) := by
  rw [← sum_deg, deg_graph]

end ArrayInput

theorem card_slot (d : Fin n → ℕ) : Fintype.card (Slot d) = ∑ v, d v := by simp

/-- **Lemma 19** with explicit numbers: error `2^{-s}` and `4 s · enumBudget (2m) L` queries. -/
theorem quantumSolvable_recover {m : ℕ} (hd : ∑ v, d v = 2 * m) (Q : Finset (Sym2 (Fin n)))
    (L : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
      (fun I o => o = if #(edges I.graph ∩ Q) ≤ L then some (edges I.graph ∩ Q) else none)
      ((1 / 2) ^ s) (4 * s * enumBudget (2 * m) L) := by
  obtain ⟨W, _, _, A, hA⟩ := theorem_11 (id : (Slot d → Fin n) → Slot d → Fin n) (slotMark Q) L hs
  rw [card_slot, hd] at hA
  refine (quantumSolvable_of_computes hA).map (Option.map (image fun p => s(p.1.1, p.2)))
    fun I _ => ⟨I.read, trivial, rfl, ?_⟩
  rintro _ rfl
  simp only [enumUpTo, id, I.card_markedSet]
  split_ifs
  · rw [Option.map_some, image_image, ← I.image_markedSet Q]
    rfl
  · rfl

end marked

/-! ## The bound of Lemma 19 -/

/-- For `0 < δ < 1/2`, some `s = O(log (1/δ))` has `2^{-s} ≤ δ`. -/
theorem exists_two_pow_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ s : ℕ, 1 ≤ s ∧ (1 / 2 : ℝ) ^ s ≤ δ ∧ (s : ℝ) ≤ 4 * Real.log (1 / δ) := by
  have h2 := Real.log_two_gt_d9
  have h1 : Real.log 2 < Real.log (1 / δ) := by
    refine Real.log_lt_log two_pos ?_
    rw [lt_div_iff₀ hδ]
    linarith
  refine ⟨⌈2 * Real.log (1 / δ)⌉₊, Nat.one_le_ceil_iff.mpr (by linarith), ?_, ?_⟩
  · rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hδ, ← one_div]
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    have h3 := Nat.le_ceil (2 * Real.log (1 / δ))
    nlinarith
  · have h3 := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log (1 / δ) by linarith)
    linarith

theorem enumBudget_le {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (enumBudget (2 * m) L : ℝ) ≤ 139264 * √(m * L) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine (Nat.floor_le (by positivity)).trans ?_
  have h1 : 1 ≤ √(m * L : ℝ) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hm' hL')
  have h2 : √(((2 * m : ℕ) : ℝ) * (L + 1)) ≤ 2 * √(m * L) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp,
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    nlinarith
  linarith

/-- **Lemma 19** (`lem:quantum-pair-recovery`). -/
theorem quantum_pair_recovery : Statement.quantum_pair_recovery := by
  refine ⟨2228224, fun n m d Q L δ hd hL hδ hδ' => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, by simp, quantumSolvable_pure (some ∅) (fun I _ => ?_) hδ.le 0⟩
    have h := I.sum_eq
    rw [hd, mul_zero, eq_comm, mul_eq_zero, card_eq_zero, or_iff_right two_ne_zero] at h
    simp [h]
  · obtain ⟨s, hs, hsδ, hs'⟩ := exists_two_pow_le hδ hδ'
    refine ⟨_, ?_, (quantumSolvable_recover hd Q L hs).mono hsδ le_rfl⟩
    have h := enumBudget_le hm hL
    push_cast
    calc 4 * (s : ℝ) * enumBudget (2 * m) L
        ≤ 4 * (4 * Real.log (1 / δ)) * (139264 * √(m * L)) :=
          mul_le_mul (by linarith) h (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) s])
      _ = _ := by ring

/-! ## Searching for one edge -/

section search

variable {ι σ : Type} (mark : ι → σ → Bool)

/-- Read the positions in the list until a letter is marked, and output that position with its
letter. At each position the prediction is that the letter is not marked. -/
def searchTree : List ι → PredTree ι σ (Option σ) Unit (Option (ι × σ))
  | [] => .leaf none
  | i :: l => .query i (scanLab mark i) (some none) () fun
      | none => searchTree l
      | some a => .leaf (some (i, a))

theorem searchTree_eval (x : ι → σ) (l : List ι) :
    (∃ i ∈ l, mark i (x i) = true ∧ (searchTree mark l).eval x = some (i, x i)) ∨
      (∀ i ∈ l, mark i (x i) = false) ∧ (searchTree mark l).eval x = none := by
  induction l with
  | nil => simp [searchTree]
  | cons i l ih =>
    cases h : mark i (x i) with
    | true => exact .inl ⟨i, by simp, h, by simp [searchTree, scanLab, h]⟩
    | false =>
      have he : (searchTree mark (i :: l)).eval x = (searchTree mark l).eval x := by
        simp [searchTree, scanLab, h]
      rw [he]
      simpa [h] using ih

theorem searchTree_visits_le (x : ι → σ) (j : Unit) (l : List ι) :
    (searchTree mark l).visits j x ≤ l.length := by
  induction l with
  | nil => simp [searchTree]
  | cons i l ih =>
    rw [searchTree, PredTree.visits_query, List.length_cons]
    cases h : mark i (x i) <;> simp only [scanLab, h] <;> simp
    omega

theorem searchTree_unpreds_le [DecidableEq σ] (x : ι → σ) (j : Unit) (l : List ι) :
    (searchTree mark l).unpreds j x ≤ 1 := by
  induction l with
  | nil => simp [searchTree]
  | cons i l ih =>
    rw [searchTree, PredTree.unpreds_query]
    cases h : mark i (x i) <;> simp only [scanLab, h] <;> simp [PredTree.unpred]
    exact ih

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- **Quantum search**, with error `2^{-s}`: the first marked position in some fixed order, with its
letter, or `none` if no position is marked. -/
theorem quantumSolvable_searchTree [Nonempty ι] {s : ℕ} (hs : 1 ≤ s) :
    QuantumSolvable (Set.univ : Set (ι → σ)) id
      (fun x o => o = (searchTree mark (univ : Finset ι).toList).eval x)
      ((1 / 2) ^ s) (4 * s * enumBudget (Fintype.card ι) 0) := by
  have h := PredTree.hasDual_eval_layered' (searchTree mark (univ : Finset ι).toList)
    (T := fun _ => (Fintype.card ι : ℝ)) (G := fun _ => 1)
    (fun _ => by exact_mod_cast Fintype.card_pos) (fun _ => one_pos)
    (fun x j => by
      have := searchTree_visits_le mark x j (univ : Finset ι).toList
      rw [length_toList, card_univ] at this
      exact_mod_cast this)
    (fun x j => by exact_mod_cast searchTree_unpreds_le mark x j _)
  obtain ⟨W, _, _, A, hA⟩ := exists_alg_amplify
    (exists_alg_of_hasDualOn (h.restrictToOn id) (by positivity)) hs
  have hb : enumBudget (Fintype.card ι) 0 =
      ⌊8192 * (1 + 8 * ∑ _ : Unit, √((Fintype.card ι : ℝ) * 1))⌋₊ := by simp [enumBudget]
  rw [hb]
  exact quantumSolvable_of_computes hA

end search

/-- **Search for an edge in `Q`**, with error `2^{-s}` and `4 s · enumBudget (2m) 0 = O(s √m)`
queries. The output is some edge in `Q`, or `none` if there is none. -/
theorem quantumSolvable_search {n m : ℕ} {d : Fin n → ℕ} (hd : ∑ v, d v = 2 * m) (hm : 1 ≤ m)
    (Q : Finset (Sym2 (Fin n))) {s : ℕ} (hs : 1 ≤ s) :
    QuantumSolvable (Set.univ : Set (ArrayInput n d)) ArrayInput.read
      (fun I o => (∃ x y, I.graph.Adj x y ∧ s(x, y) ∈ Q ∧ o = some (x, y)) ∨
        (∀ x y, I.graph.Adj x y → s(x, y) ∉ Q) ∧ o = none)
      ((1 / 2) ^ s) (4 * s * enumBudget (2 * m) 0) := by
  have hcard : Fintype.card (Slot d) = 2 * m := (card_slot d).trans hd
  have : Nonempty (Slot d) := Fintype.card_pos_iff.mp (by omega)
  rw [← hcard]
  refine (quantumSolvable_searchTree (slotMark (d := d) Q) hs).map
    (Option.map fun p => (p.1.1, p.2)) fun I _ => ⟨I.read, trivial, rfl, ?_⟩
  rintro _ rfl
  obtain ⟨i, -, hi, h⟩ | ⟨hno, h⟩ :=
    searchTree_eval (slotMark Q) I.read (univ : Finset (Slot d)).toList
  · exact .inl ⟨i.1, I.read i, (I.adj_iff _ _).mpr ⟨i.2, rfl⟩, (of_decide_eq_true hi).2,
      by rw [h]; rfl⟩
  · refine .inr ⟨fun x y hxy hQ => ?_, by rw [h]; rfl⟩
    have h1 : s(x, y) ∈ (markedSet (slotMark Q) I.read).image fun s => s(s.1, I.read s) := by
      rw [I.image_markedSet Q]
      exact mem_inter.mpr ⟨mem_edges.mpr hxy, hQ⟩
    obtain ⟨i, hi, -⟩ := mem_image.mp h1
    simpa [hno i (by simp)] using (mem_filter.mp hi).2

end ExactKCut
