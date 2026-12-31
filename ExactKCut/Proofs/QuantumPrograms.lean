import ExactKCut.AdjacencyArrays
import QuantumQueryComplexity.Quantum.DecisionTree
import QuantumQueryComplexity.Quantum.IndexCopy
import QuantumQueryComplexity.Quantum.ReadAll
import QuantumQueryProblems.MinimumCut.Upper.Compose

/-!
# Composing quantum query algorithms

Rules for `QuantumSolvable`, which build a quantum algorithm step by step. In `QuantumSolvable.bind`
the second algorithm depends on the output `o` of the first one, and it only has to work on the
inputs for which `o` is good. So in a proof the set `𝒳` records what is known about the input.
-/

namespace ExactKCut

open Finset QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper
open scoped Classical

variable {ι κ σ τ X Y O O' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {𝒳 : Set X} {𝒴 : Set Y}
  {read : X → ι → σ} {read' : Y → ι → σ} {R : X → O → Prop} {S : X → O' → Prop}
  {S' : Y → O' → Prop} {ε ε₁ ε₂ : ℝ} {q q₁ q₂ : ℕ}

/-- An output that is good on all inputs can be given after any number of queries, also after
none. -/
theorem quantumSolvable_pure (o : O) (h : ∀ x ∈ 𝒳, R x o) (hε : 0 ≤ ε) (q : ℕ) :
    QuantumSolvable 𝒳 read R ε q := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg ι σ o, fun x => ?_⟩
  have h1 : successProbOn (constAlg ι σ o) q (fun x : 𝒳 => read x) (fun x => R x) x = 1 := by
    rw [successProbOn, goodProb_eq_sum_ite]
    refine (sum_congr rfl fun _ _ => ite_eq_left (h x x.2)).trans ?_
    rw [← qNormSq_def]
    exact (constAlg ι σ o).state_isQState _ _
  rw [h1]
  linarith

/-- Processing the output is free, and only the answers of the oracle matter: if every input
`y ∈ 𝒴` is answered like some `x ∈ 𝒳`, and `f` maps the good outputs of `x` to good outputs of `y`,
then an algorithm for `𝒳` gives one for `𝒴`. -/
theorem QuantumSolvable.map (h : QuantumSolvable 𝒳 read R ε q) (f : O → O')
    (hf : ∀ y ∈ 𝒴, ∃ x ∈ 𝒳, read x = read' y ∧ ∀ o, R x o → S' y (f o)) :
    QuantumSolvable 𝒴 read' S' ε q := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨W, hW, hW', A.postcomp f, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨x, hx, hxy, hR⟩ := hf y hy
  refine (hA ⟨x, hx⟩).trans ?_
  rw [successProbOn, successProbOn, QAlg.postcomp_state, QAlg.postcomp_readout]
  dsimp only
  rw [hxy]
  exact goodProb_mono _ hR _

/-- An algorithm for a family works on every smaller family. -/
theorem QuantumSolvable.subset {𝒳' : Set X} (h : QuantumSolvable 𝒳 read R ε q) (h' : 𝒳' ⊆ 𝒳) :
    QuantumSolvable 𝒳' read R ε q :=
  h.map id fun x hx => ⟨x, h' hx, rfl, fun _ h => h⟩

/-- A larger error and more queries are allowed. -/
theorem QuantumSolvable.mono (h : QuantumSolvable 𝒳 read R ε₁ q₁) (hε : ε₁ ≤ ε₂) (hq : q₁ ≤ q₂) :
    QuantumSolvable 𝒳 read R ε₂ q₂ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨W, _, _, A, hA⟩ := h
  refine ⟨CtrlWork ι W, inferInstance, inferInstance, padAlg A q₁ n, fun x => ?_⟩
  refine (sub_le_sub_left hε 1).trans ((hA x).trans_eq ?_)
  rw [successProbOn, successProbOn, padAlg_state, goodProb, goodProb]
  exact (qProb_embedCtrl (fun p => decide (R x (A.readout p))) false _ true).symm

/-- **Running one algorithm after another**, on a finite family of inputs. The second algorithm is
chosen by the output `o` of the first one, and works on the inputs for which `o` is good. The errors
and the queries add up. -/
theorem QuantumSolvable.bind [Finite 𝒳] (h₁ : QuantumSolvable 𝒳 read R ε₁ q₁) (hε₂ : 0 ≤ ε₂)
    (h₂ : ∀ o, QuantumSolvable {x ∈ 𝒳 | R x o} read S ε₂ q₂) :
    QuantumSolvable 𝒳 read S (ε₁ + ε₂) (q₁ + q₂) := by
  have := Fintype.ofFinite 𝒳
  obtain ⟨W, hW, hW', A, hA⟩ := solves_seq (X := 𝒳) (R₁ := fun x => R x)
    (R₂ := fun x p => S x p.2) h₁ (fun o => by
      obtain ⟨W, hW, hW', A, hA⟩ := h₂ o
      exact ⟨W, hW, hW', A, fun x hx => hA ⟨x, x.2, hx⟩⟩) hε₂
  exact ⟨W, hW, hW', _, solves_postcomp hA Prod.snd fun _ _ h => h⟩

/-- **Renaming the queries.** If the query `j` to the first oracle is the query `e j` to the second
one, then an algorithm for the first oracle works for the second one, with as many queries. -/
theorem QuantumSolvable.reindex (e : κ → ι)
    (h : QuantumSolvable 𝒳 (fun x j => read x (e j)) R ε q) : QuantumSolvable 𝒳 read R ε q := by
  obtain ⟨W, _, _, A, hA⟩ := h
  obtain ⟨W', _, hW', B, hB⟩ := (realizes_of_alg id A q).reindex e
  refine ⟨W', _, hW', B, fun x => (hA x).trans_eq ?_⟩
  have h1 (p) : A.readout p ∈ univ.image A.readout ∪ univ.image B.readout :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ p))
  have h2 (p) : B.readout p ∈ univ.image A.readout ∪ univ.image B.readout :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ p))
  rw [successProbOn, successProbOn, goodProb_eq_sum_of_mem _ _ _ _ h1,
    goodProb_eq_sum_of_mem _ _ _ _ h2]
  refine sum_congr rfl fun o _ => ?_
  split_ifs
  · exact (hB (read x) o).symm
  · rfl

/-- **Changing the oracle.** If each answer of the first oracle is computed from one answer of the
second oracle, then two queries to the second oracle simulate one query to the first. -/
theorem QuantumSolvable.simulate (e : κ → ι) (g : κ → σ → τ)
    (h : QuantumSolvable 𝒳 (fun x j => g j (read x (e j))) R ε q) :
    QuantumSolvable 𝒳 read R ε (2 * q) := by
  obtain ⟨W, _, _, A, hA⟩ := h
  obtain ⟨W', hW, hW', B, hB⟩ := exists_readsSim one_pos (fun j _ => e j) (fun j a => g j (a 0)) A
  refine ⟨W', hW, hW', B, fun x => (hA x).trans_eq ?_⟩
  exact (hB q (read x) (R x)).symm

/-- An algorithm that computes a function solves the corresponding problem. -/
theorem quantumSolvable_of_computes {W : Type} [Fintype W] [DecidableEq W] [DecidableEq O]
    {f : X → O} {A : QAlg ι σ O W} (h : ComputesWithErrorOn A q read f ε) :
    QuantumSolvable Set.univ read (fun x o => o = f x) ε q := by
  refine ⟨W, inferInstance, inferInstance, A, fun x => (h x).trans_eq ?_⟩
  rw [QAlg.prob, ← goodProb_eq, successProbOn]
  congr!

/-- Reading the positions `e j`, with one query each and no error. The alphabet is not empty. -/
theorem quantumSolvable_reads [Nonempty σ] (e : κ → ι) :
    QuantumSolvable 𝒳 read (fun x (o : κ → σ) => o = fun j => read x (e j)) 0
      (Fintype.card κ) := by
  obtain ⟨A, hA⟩ := exists_computesWithErrorOn (read := (id : (κ → σ) → κ → σ)) (f := id)
    (fun _ _ h => h) le_rfl
  exact ((quantumSolvable_of_computes hA).map id fun y _ =>
    ⟨fun j => read y (e j), trivial, rfl, fun _ h => h⟩).reindex e

end ExactKCut
