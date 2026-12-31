import ExactKCut.Proofs.Counting

/-!
# Lemma 13: Algorithm 1 selects at most `n / q` partitions

The potential of the paper: an atom with `x` vertices contributes `max (⌊x / q⌋ - 1) 0`. Refining
the atoms never increases the total. A selected partition lowers it, because at least two of the
pieces into which it cuts some atom have size at least `q`.
-/

namespace ExactKCut

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {k : ℕ} {q : ℝ}

/-- The contribution `max (⌊x / q⌋ - 1) 0` of an atom with `x` vertices. -/
noncomputable def blocks (q : ℝ) (x : ℕ) : ℕ := ⌊(x : ℝ) / q⌋₊ - 1

theorem blocks_mono (hq : 0 < q) : Monotone (blocks q) := fun x y h =>
  Nat.sub_le_sub_right (Nat.floor_mono (by gcongr)) 1

theorem blocks_of_lt (hq : 0 < q) {x : ℕ} (h : (x : ℝ) < q) : blocks q x = 0 := by
  rw [blocks, Nat.floor_eq_zero.mpr ((div_lt_one hq).mpr h)]

/-- Cutting an atom into two pieces of size at least `q` loses a block. -/
theorem blocks_add_lt (hq : 0 < q) {x y : ℕ} (hx : q ≤ x) (hy : q ≤ y) :
    blocks q x + blocks q y < blocks q (x + y) := by
  have h1 : 1 ≤ ⌊(x : ℝ) / q⌋₊ := Nat.le_floor (by simpa using (one_le_div hq).mpr hx)
  have h2 : 1 ≤ ⌊(y : ℝ) / q⌋₊ := Nat.le_floor (by simpa using (one_le_div hq).mpr hy)
  have h3 : ⌊(x : ℝ) / q⌋₊ + ⌊(y : ℝ) / q⌋₊ ≤ ⌊((x + y : ℕ) : ℝ) / q⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    rw [add_div]
    exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
  simp only [blocks]
  omega

theorem blocks_add_le (hq : 0 < q) (x y : ℕ) : blocks q x + blocks q y ≤ blocks q (x + y) := by
  rcases lt_or_ge (x : ℝ) q with hx | hx
  · rw [blocks_of_lt hq hx, zero_add]
    exact blocks_mono hq (Nat.le_add_left y x)
  rcases lt_or_ge (y : ℝ) q with hy | hy
  · rw [blocks_of_lt hq hy, add_zero]
    exact blocks_mono hq (Nat.le_add_right x y)
  exact (blocks_add_lt hq hx hy).le

theorem sum_blocks_le (hq : 0 < q) {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, blocks q (f i) ≤ blocks q (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (blocks_add_le hq _ _)

theorem sum_blocks_lt (hq : 0 < q) {ι : Type} {s : Finset ι} {f : ι → ℕ} {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≠ j) (hfi : q ≤ f i) (hfj : q ≤ f j) :
    ∑ i ∈ s, blocks q (f i) < blocks q (∑ i ∈ s, f i) := by
  rw [← add_sum_erase s _ hi, ← add_sum_erase s f hi]
  refine (Nat.add_le_add_left (sum_blocks_le hq _ _) _).trans_lt (blocks_add_lt hq hfi ?_)
  refine hfj.trans (Nat.cast_le.mpr ?_)
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hij.symm, hj⟩)

variable [DecidableEq V]

theorem atom_insert (𝒦 : Finset (KPartition V k)) (P : KPartition V k) (x : V) :
    atom (insert P 𝒦) x = atom 𝒦 x ∩ P.part (P.label x) := by
  ext y
  simp [atom, and_comm]

/-- The paper's potential `Φ`, summed over the atoms of `𝒦`. -/
noncomputable def potential (q : ℝ) (𝒦 : Finset (KPartition V k)) : ℕ :=
  ∑ R ∈ univ.image (atom 𝒦), blocks q #R

theorem potential_insert_lt (hq : 0 < q) {𝒦 : Finset (KPartition V k)} {P : KPartition V k}
    {rel : Finset (Fin k)} (h : Splits 𝒦 rel q P) :
    potential q (insert P 𝒦) < potential q 𝒦 := by
  obtain ⟨x, i, -, j, -, hij, hi, hj⟩ := h
  have hle (R : Finset V) : ∑ l, blocks q #(R ∩ P.part l) ≤ blocks q #R :=
    (sum_blocks_le hq _ _).trans_eq (by rw [P.sum_card_inter_part])
  calc potential q (insert P 𝒦)
      ≤ ∑ p ∈ univ.image (atom 𝒦) ×ˢ univ, blocks q #(p.1 ∩ P.part p.2) := by
        refine (sum_le_sum_of_subset fun R hR => ?_).trans
          (sum_image_le_of_nonneg (g := fun p : Finset V × Fin k => p.1 ∩ P.part p.2)
            fun _ _ => Nat.zero_le _)
        obtain ⟨y, -, rfl⟩ := mem_image.mp hR
        exact mem_image.mpr ⟨(atom 𝒦 y, P.label y), by simp, (atom_insert 𝒦 P y).symm⟩
    _ = ∑ R ∈ univ.image (atom 𝒦), ∑ l, blocks q #(R ∩ P.part l) := sum_product _ _ _
    _ < potential q 𝒦 := by
        refine sum_lt_sum (fun R _ => hle R) ⟨atom 𝒦 x, mem_image_of_mem _ (mem_univ x), ?_⟩
        exact (sum_blocks_lt hq (mem_univ i) (mem_univ j) hij hi hj).trans_eq
          (by rw [P.sum_card_inter_part])

theorem potential_empty_le :
    potential q (∅ : Finset (KPartition V k)) ≤ blocks q (Fintype.card V) := by
  have h : univ.image (atom (∅ : Finset (KPartition V k))) ⊆ {(univ : Finset V)} := by
    intro R hR
    obtain ⟨x, -, rfl⟩ := mem_image.mp hR
    simp [atom]
  exact (sum_le_sum_of_subset h).trans (by simp)

/-- **Lemma 13** (`lem:selection-count`). -/
theorem selection_count : Statement.selection_count := by
  intro V _ _ k ℱ 𝒦 rel q hq h
  have key : #𝒦 + potential q 𝒦 ≤ blocks q (Fintype.card V) := by
    induction h with
    | start => simpa using potential_empty_le
    | step _ hP hs ih =>
      rw [card_insert_of_notMem (mem_sdiff.mp hP).2]
      have := potential_insert_lt hq hs
      omega
  calc (#𝒦 : ℝ) ≤ ⌊(Fintype.card V : ℝ) / q⌋₊ := by
        exact_mod_cast ((Nat.le_add_right _ _).trans key).trans (Nat.sub_le _ _)
    _ ≤ Fintype.card V / q := Nat.floor_le (by positivity)

section select

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (ℱ : Finset (KPartition V k))
  (rel : KPartition V k → Finset (Fin k)) (q : ℝ)

/-- An output of Algorithm 1, for the algorithms that run it. -/
noncomputable def select : Finset (KPartition V k) := (Checks.exists_isSelection ℱ rel q).choose

theorem isSelection_select : IsSelection ℱ rel q (select ℱ rel q) :=
  (Checks.exists_isSelection ℱ rel q).choose_spec

end select

end ExactKCut
