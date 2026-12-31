import ExactKCut.AdjacencyArrays
import QuantumQueryProblems.MinimumCut.Lower.Transfer

/-!
# Quantum lower bounds from changes of a single bit

The inputs `I z` are computed from strings `z` of bits, and each query to `I z` reads at most one
bit of `z` (`IsLocal`). If many changes of a single bit change the answer, then many queries are
necessary. This is Ambainis's adversary bound for strings that differ in one bit. It is proved here
from the adversary bound of the library.

Two cases are used. To tell strings of Hamming weight `k` from strings of weight `k - 1` takes
`Ω(√(k (N - k + 1)))` queries, a bound of Nayak and Wu that the paper quotes. To find the parity of
`N` bits takes `Ω(N)` queries.
-/

namespace ExactKCut

open Finset QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Lower
open scoped Classical Matrix Matrix.Norms.L2Operator

/-- If a matrix has at least one row, each row has sum at least `a ≥ 0` and each column has sum at
least `b ≥ 0`, then the norm of the matrix is at least `√(a b)`. -/
theorem sqrt_mul_le_norm {Y X : Type} [Fintype Y] [Fintype X] [Nonempty Y] (Γ : Matrix Y X ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hrow : ∀ y, a ≤ ∑ x, Γ y x)
    (hcol : ∀ x, b ≤ ∑ y, Γ y x) : √(a * b) ≤ ‖Γ‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · obtain ⟨y⟩ := ‹Nonempty Y›
    have : a = 0 := le_antisymm (by simpa using hrow y) ha
    rw [this, zero_mul]
    positivity
  have hY' : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hX' : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h1 : Fintype.card Y * a ≤ ∑ y, ∑ x, Γ y x := by
    simpa using card_nsmul_le_sum univ (fun y => ∑ x, Γ y x) a fun y _ => hrow y
  have h2 : Fintype.card X * b ≤ ∑ y, ∑ x, Γ y x := by
    rw [show ∑ y, ∑ x, Γ y x = ∑ x, ∑ y, Γ y x from sum_comm]
    simpa using card_nsmul_le_sum univ (fun x => ∑ y, Γ y x) b fun x _ => hcol x
  have h3 : ∑ y, ∑ x, Γ y x ≤ ‖Γ‖ * √(Fintype.card Y) * √(Fintype.card X) := by
    have h := (le_abs_self _).trans (abs_dotProduct_mulVec_le_rect Γ (fun _ => 1) fun _ => 1)
    simpa [dotProduct, Matrix.mulVec] using h
  have h4 := mul_le_mul (h1.trans h3) (h2.trans h3) (by positivity) (by positivity)
  have h5 : (‖Γ‖ * √(Fintype.card Y) * √(Fintype.card X)) *
      (‖Γ‖ * √(Fintype.card Y) * √(Fintype.card X)) =
        Fintype.card Y * Fintype.card X * ‖Γ‖ ^ 2 := by
    calc _ = √(Fintype.card Y) ^ 2 * √(Fintype.card X) ^ 2 * ‖Γ‖ ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hY'.le, Real.sq_sqrt hX'.le]
  refine le_of_mul_le_mul_left ?_ (mul_pos hY' hX')
  rw [h5] at h4
  linarith

/-! ## Changes of a single bit -/

variable {U : Type} [DecidableEq U]

/-- The string `z` with the bit `u` flipped. -/
def flipBit (z : U → Bool) (u : U) : U → Bool := Function.update z u (!z u)

theorem flipBit_self (z : U → Bool) (u : U) : flipBit z u u = !z u := Function.update_self ..

theorem flipBit_of_ne (z : U → Bool) {u v : U} (h : v ≠ u) : flipBit z u v = z v :=
  Function.update_of_ne h ..

theorem flipBit_injective (z : U → Bool) : Function.Injective (flipBit z) := fun u v h => by
  by_contra hne
  have h1 := congrFun h u
  rw [flipBit_self, flipBit_of_ne z hne] at h1
  simp at h1

theorem flipBit_flipBit (z : U → Bool) (u : U) : flipBit (flipBit z u) u = z := by
  funext v
  by_cases h : v = u
  · subst h
    simp [flipBit_self]
  · rw [flipBit_of_ne _ h, flipBit_of_ne _ h]

variable [Fintype U] {ι σ X O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {𝒳 : Set X} {read : X → ι → σ} {Good : X → O → Prop}

/-- **The adversary bound for changes of a single bit.** Let the inputs `I z` be computed from
strings `z` such that each query reads at most one bit. Let `A` and `B` be sets of strings, with `A`
not empty, whose inputs belong to the family `𝒳`, and let `dec` tell from every good output whether
the string is in `A` or in `B`. If at least `a` changes of a single bit lead from each string in `A`
to `B`, and at least `b` lead from each string in `B` to `A`, then `√(a b) / 36` queries are
necessary. -/
theorem quantumNeeds_of_flips (I : (U → Bool) → X) (hI : IsLocal fun z => read (I z))
    (A B : Set (U → Bool)) (dec : O → Bool)
    (hA : ∀ z ∈ A, I z ∈ 𝒳 ∧ ∀ o, Good (I z) o → dec o = true)
    (hB : ∀ z ∈ B, I z ∈ 𝒳 ∧ ∀ o, Good (I z) o → dec o = false)
    (hne : A.Nonempty) {a b : ℕ}
    (ha : ∀ z ∈ A, ∃ S : Finset U, a ≤ #S ∧ ∀ u ∈ S, flipBit z u ∈ B)
    (hb : ∀ z ∈ B, ∃ S : Finset U, b ≤ #S ∧ ∀ u ∈ S, flipBit z u ∈ A) :
    QuantumNeeds 𝒳 read Good (√(a * b) / 36) := by
  rintro q ⟨W, _, _, alg, hq⟩
  have : Nonempty A := hne.to_subtype
  -- the algorithm tells `A` from `B`
  have h1 : SolvesWithErrorOn alg q
      (Sum.elim (fun y : A => read (I y)) fun x : B => read (I x))
      (fun p => Good (I (Sum.elim Subtype.val Subtype.val p))) (1 / 3) := by
    rintro (y | x)
    · exact hq ⟨I y, (hA y y.2).1⟩
    · exact hq ⟨I x, (hB x x.2).1⟩
  have h2 := computesWithErrorOn_postcomp_of_solves h1 dec
    (f := Sum.elim (fun _ => true) fun _ => false) (by
      rintro (y | x) o ho
      · exact (hA y y.2).2 o ho
      · exact (hB x x.2).2 o ho)
  -- the adversary matrix has a one for each change of a single bit
  let Γ : Matrix A B ℝ := Matrix.of fun y x => if ∃ u, x.1 = flipBit y.1 u then 1 else 0
  have hmask (u : U) : ‖Γ ⊙ rectDOn (Subtype.val : A → U → Bool) (Subtype.val : B → U → Bool) u‖ ≤
      1 := by
    have hM : Γ ⊙ rectDOn (Subtype.val : A → U → Bool) (Subtype.val : B → U → Bool) u =
        Matrix.of fun y x => if x.1 = flipBit y.1 u then 1 else 0 := by
      ext y x
      simp only [Γ, Matrix.hadamard_apply, Matrix.of_apply, rectDOn]
      by_cases h : ∃ v, x.1 = flipBit y.1 v
      · obtain ⟨v, hv⟩ := h
        by_cases huv : u = v
        · subst huv
          simp [hv, flipBit_self]
        · have h3 : x.1 ≠ flipBit y.1 u := fun h' => huv (flipBit_injective _ (h'.symm.trans hv))
          rw [ite_eq_right h3, hv, flipBit_of_ne _ huv]
          simp
      · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨u, h'⟩, zero_mul]
    have h01 (y : A) (x : B) : (0 : ℝ) ≤ if x.1 = flipBit y.1 u then 1 else 0 := by
      split_ifs <;> norm_num
    rw [hM]
    refine (schur_test _ _ _ h01 h01 (fun y x => (sq _).le) (α := 1) (β := 1) (fun y => ?_)
      fun x => ?_).trans_eq (by simp)
    · simp only [sum_boole]
      refine Nat.cast_le_one.mpr (card_le_one.mpr fun x hx x' hx' => ?_)
      rw [mem_filter_univ] at hx hx'
      exact Subtype.ext (hx.trans hx'.symm)
    · simp only [sum_boole]
      refine Nat.cast_le_one.mpr (card_le_one.mpr fun y hy y' hy' => ?_)
      rw [mem_filter_univ] at hy hy'
      exact Subtype.ext (by rw [← flipBit_flipBit y.1 u, ← hy, hy', flipBit_flipBit])
  have hnorm : √(a * b) ≤ ‖Γ‖ := by
    refine sqrt_mul_le_norm Γ (Nat.cast_nonneg a) (Nat.cast_nonneg b) (fun y => ?_) fun x => ?_
    · obtain ⟨S, hS, hSB⟩ := ha y y.2
      simp only [Γ, Matrix.of_apply, sum_boole]
      refine Nat.cast_le.mpr (hS.trans ?_)
      rw [← card_image_of_injective S (flipBit_injective y.1)]
      refine (card_le_card fun x hx => ?_).trans (card_image_le (f := Subtype.val))
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨⟨_, hSB u hu⟩, (mem_filter_univ _).mpr ⟨u, rfl⟩, rfl⟩
    · obtain ⟨S, hS, hSA⟩ := hb x x.2
      simp only [Γ, Matrix.of_apply, sum_boole]
      refine Nat.cast_le.mpr (hS.trans ?_)
      rw [← card_image_of_injective S (flipBit_injective x.1)]
      refine (card_le_card fun y hy => ?_).trans (card_image_le (f := Subtype.val))
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr
        ⟨⟨_, hSA u hu⟩, (mem_filter_univ _).mpr ⟨u, (flipBit_flipBit _ _).symm⟩, rfl⟩
  have h3 := le_of_computes_rect_local hI (Subtype.val : A → U → Bool) (Subtype.val : B → U → Bool)
    Γ one_pos hmask _ q h2
  rw [div_one] at h3
  linarith

/-! ## Hamming weight and parity -/

theorem hw_flipBit_of_true {z : U → Bool} {u : U} (h : z u = true) :
    hw (flipBit z u) + 1 = hw z := by
  have h1 : ones (flipBit z u) = (ones z).erase u := by
    ext v
    by_cases hv : v = u
    · subst hv
      simp [ones, flipBit_self, h]
    · simp [ones, flipBit_of_ne _ hv, hv]
  rw [hw, h1, hw, card_erase_add_one (by simpa [ones] using h)]

theorem hw_flipBit_of_false {z : U → Bool} {u : U} (h : z u = false) :
    hw (flipBit z u) = hw z + 1 := by
  rw [← hw_flipBit_of_true (z := flipBit z u) (u := u) (by simp [flipBit_self, h]), flipBit_flipBit]

/-- **Hamming weight** `k` or `k - 1`, for `k ≤ N`. Let the inputs `I z` be computed from strings
`z` of `N` bits such that each query reads at most one bit. For the strings of these two weights let
the inputs belong to the family `𝒳`, and let `dec` tell from every good output which weight it is.
Then `√(k (N + 1 - k)) / 36` queries are necessary. -/
theorem quantumNeeds_of_weight (I : (U → Bool) → X) (hI : IsLocal fun z => read (I z)) {k : ℕ}
    (hkN : k ≤ Fintype.card U) (dec : O → Bool)
    (h : ∀ z, hw z = k ∨ hw z + 1 = k →
      I z ∈ 𝒳 ∧ ∀ o, Good (I z) o → (dec o = true ↔ hw z = k)) :
    QuantumNeeds 𝒳 read Good (√(k * (Fintype.card U + 1 - k : ℕ)) / 36) := by
  refine quantumNeeds_of_flips I hI {z | hw z = k} {z | hw z + 1 = k} dec
    (fun z hz => ⟨(h z (.inl hz)).1, fun o ho => ((h z (.inl hz)).2 o ho).mpr hz⟩)
    (fun z (hz : hw z + 1 = k) => ⟨(h z (.inr hz)).1, fun o ho => Bool.eq_false_iff.mpr
      (mt ((h z (.inr hz)).2 o ho).mp (by omega))⟩) ?_ ?_ ?_
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset U)) (n := k) (by simpa)
    refine ⟨fun u => decide (u ∈ S), ?_⟩
    rw [Set.mem_ofPred_eq, hw, ones]
    simpa using hS
  · exact fun z hz => ⟨ones z, hz.symm.le, fun u hu =>
      (hw_flipBit_of_true (by simpa [ones] using hu)).trans hz⟩
  · refine fun z hz => ⟨(ones z)ᶜ, ?_, fun u hu =>
      (hw_flipBit_of_false (by simpa [ones] using hu)).trans hz⟩
    have : #(ones z) + 1 = k := hz
    rw [card_compl]
    omega

/-- **Parity** of `N ≥ 1` bits. Let the inputs `I z` be computed from strings `z` of `N` bits such
that each query reads at most one bit. Let all of them belong to the family `𝒳`, and let `dec` tell
from every good output whether the number of ones is odd. Then `N / 36` queries are necessary. -/
theorem quantumNeeds_of_parity [Nonempty U] (I : (U → Bool) → X)
    (hI : IsLocal fun z => read (I z)) (dec : O → Bool)
    (h : ∀ z, I z ∈ 𝒳 ∧ ∀ o, Good (I z) o → (dec o = true ↔ Odd (hw z))) :
    QuantumNeeds 𝒳 read Good (Fintype.card U / 36) := by
  have hflip (z : U → Bool) (u : U) : Odd (hw (flipBit z u)) ↔ ¬Odd (hw z) := by
    cases hu : z u
    · rw [hw_flipBit_of_false hu, Nat.odd_add_one]
    · rw [← hw_flipBit_of_true hu, Nat.odd_add_one, not_not]
  have key := quantumNeeds_of_flips (𝒳 := 𝒳) (Good := Good) I hI {z | Odd (hw z)}
    {z | ¬Odd (hw z)} dec (fun z hz => ⟨(h z).1, fun o ho => ((h z).2 o ho).mpr hz⟩)
    (fun z hz => ⟨(h z).1, fun o ho => by simpa using mt ((h z).2 o ho).mp hz⟩)
    (a := Fintype.card U) (b := Fintype.card U) ?_
    (fun z hz => ⟨univ, card_univ.ge, fun u _ h' => (hflip z u).mp h' hz⟩)
    fun z hz => ⟨univ, card_univ.ge, fun u _ => (hflip z u).mpr hz⟩
  · rwa [Real.sqrt_mul_self (Nat.cast_nonneg _)] at key
  · obtain ⟨u⟩ := ‹Nonempty U›
    by_cases h0 : Odd (hw fun _ : U => false)
    · exact ⟨_, h0⟩
    · exact ⟨_, (hflip _ u).mpr h0⟩

end ExactKCut
