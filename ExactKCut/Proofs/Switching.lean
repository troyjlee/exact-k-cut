import ExactKCut.Checks
import ExactKCut.Proofs.QuantumAdversary

/-!
# Switching edges between two copies of a graph

The hard inputs of Theorem 20, Corollary 21 and Proposition 22 are made of two copies of a graph `B`
on the vertices `(0, u)` and `(1, u)`. To *switch* an edge `uv` of `B` means to replace its copies
`(0, u)(0, v)` and `(1, u)(1, v)` by `(0, u)(1, v)` and `(1, u)(0, v)`. One bit of a string `z` says
whether `uv` is switched.

A switch keeps all degrees, and changes one entry in the array of each of the four vertices. So the
graphs have adjacency arrays in which each entry depends on at most one bit of `z`. The manuscript
takes this method from the lower bound of Apers and Lee for the global minimum cut.
-/

namespace ExactKCut

open Finset QuantumQueryProblems.MinimumCut.Lower Checks
open scoped Classical

variable {U V W α : Type}

/-! ## Arrays whose entries depend on one bit -/

/-- The graphs `G z` arise from one graph `G₀` by exchanging neighbours: `σ z v` is an involution
that maps the neighbours of `v` in `G₀` to the neighbours of `v` in `G z`. For given `v` and `w`,
the vertex `σ z v w` depends on at most one bit of `z`. -/
def OneBitArrays (G : (U → Bool) → SimpleGraph V) : Prop :=
  ∃ (G₀ : SimpleGraph V) (σ : (U → Bool) → V → V → V),
    (∀ z v, Function.Involutive (σ z v)) ∧ (∀ z v w, (G z).Adj v w ↔ G₀.Adj v (σ z v w)) ∧
    ∀ v w, ∃ u, ∃ g : Bool → V, ∀ z, σ z v w = g (z u)

/-- Name the vertices by `e`. Then all graphs `G z` have the same degrees `d`, and they have
adjacency arrays `I z` in which each entry depends on at most one bit of `z`. -/
theorem OneBitArrays.exists_inputs {G : (U → Bool) → SimpleGraph V} (h : OneBitArrays G) {n : ℕ}
    (e : V ≃ Fin n) : ∃ (d : Fin n → ℕ) (I : (U → Bool) → ArrayInput n d),
      (∀ z, (I z).graph = (G z).map e) ∧ IsLocal fun z => (I z).read := by
  obtain ⟨G₀, σ, hσ, hG, hloc⟩ := h
  have : Finite V := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite V
  let f (v : Fin n) := (Fintype.equivFin (G₀.neighborSet (e.symm v))).symm
  refine ⟨_, fun z => ⟨(G z).map e, fun v i => e (σ z (e.symm v) (f v i)), fun v => ?_, ?_⟩,
    fun _ => rfl, ?_⟩
  · exact e.injective.comp ((hσ z _).injective.comp (Subtype.val_injective.comp (f v).injective))
  · intro v w
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    have hadj : ((G z).map e).Adj (e v) (e w) ↔ (G z).Adj v w :=
      SimpleGraph.map_adj_apply (f := e.toEmbedding)
    rw [hadj, hG]
    constructor
    · intro h
      refine ⟨(f (e v)).symm ⟨σ z v w, by simpa using h⟩, ?_⟩
      simp [hσ z v w]
    · rintro ⟨i, hi⟩
      have h1 := e.injective hi
      have h2 : G₀.Adj (e.symm (e v)) (f (e v) i) := (f (e v) i).2
      generalize (f (e v) i : V) = x at h1 h2
      rw [e.symm_apply_apply] at h1 h2
      rwa [← h1, hσ z v]
  · rintro ⟨v, i⟩
    obtain ⟨u, g, hg⟩ := hloc (e.symm v) (f v i)
    exact ⟨u, e ∘ g, fun z => congrArg e (hg z)⟩

/-- One may add further vertices `W` and fixed edges `P`, none of them between old vertices. -/
theorem OneBitArrays.sup [Nonempty U] {G : (U → Bool) → SimpleGraph V} (h : OneBitArrays G)
    {P : SimpleGraph (V ⊕ W)} (hP : ∀ u v, ¬P.Adj (.inl u) (.inl v)) :
    OneBitArrays fun z => (G z).map Function.Embedding.inl ⊔ P := by
  obtain ⟨G₀, σ, hσ, hG, hloc⟩ := h
  refine ⟨G₀.map Function.Embedding.inl ⊔ P,
    fun z a => Sum.elim (fun v => Sum.map (σ z v) id) (fun _ => id) a, ?_, ?_, ?_⟩
  · rintro z (v | r) (w | s) <;> simp [hσ z _ _]
  · rintro z (v | r) (w | s) <;> simp [hP, hG]
  · rintro (v | r) (w | s)
    · obtain ⟨u, g, hg⟩ := hloc v w
      exact ⟨u, fun b => .inl (g b), fun z => congrArg Sum.inl (hg z)⟩
    all_goals exact ⟨Classical.arbitrary U, fun _ => _, fun _ => rfl⟩

/-! ## Switched edges -/

/-- Two copies of the graph `B`, on the vertices `(0, u)` and `(1, u)`, in which the edges in `F`
are switched: these join different copies. -/
def twoCopies (B F : SimpleGraph α) : SimpleGraph (Bool × α) where
  Adj v w := B.Adj v.2 w.2 ∧ (v.1 ≠ w.1 ↔ F.Adj v.2 w.2)
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [ne_comm, F.adj_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The graph whose edges are the pairs `φ u` with `z u = 1` and two distinct endpoints. -/
def pairGraph (φ : U ↪ Sym2 α) (z : U → Bool) : SimpleGraph α :=
  SimpleGraph.fromEdgeSet {e | ∃ u, z u = true ∧ φ u = e}

theorem pairGraph_adj {φ : U ↪ Sym2 α} {z : U → Bool} {a b : α} :
    (pairGraph φ z).Adj a b ↔ (∃ u, z u = true ∧ φ u = s(a, b)) ∧ a ≠ b :=
  SimpleGraph.fromEdgeSet_adj _

theorem pairGraph_adj_of_eq {φ : U ↪ Sym2 α} (z : U → Bool) {u : U} {a b : α} (h : φ u = s(a, b))
    (hab : a ≠ b) : (pairGraph φ z).Adj a b ↔ z u = true := by
  rw [pairGraph_adj, and_iff_left hab]
  constructor
  · rintro ⟨v, hv, h'⟩
    rwa [← φ.injective (h'.trans h.symm)]
  · exact fun h' => ⟨u, h', h⟩

/-- Take two copies of the graph `B`, and switch the edges of `B` among the pairs `φ u` with
`z u = 1`. Then each entry of the arrays depends on at most one bit of `z`. -/
theorem oneBitArrays_twoCopies [Nonempty U] (B : SimpleGraph α) (φ : U ↪ Sym2 α) :
    OneBitArrays fun z => twoCopies B (pairGraph φ z) := by
  refine ⟨twoCopies B ⊥, fun z v w => (w.1 ^^ decide ((pairGraph φ z).Adj v.2 w.2), w.2),
    ?_, ?_, ?_⟩
  · rintro z v w
    simp
  · rintro z ⟨a, u⟩ ⟨b, v⟩
    refine and_congr_right fun _ => ?_
    by_cases h : (pairGraph φ z).Adj u v <;> cases a <;> cases b <;> simp [h]
  · rintro ⟨a, x⟩ ⟨b, y⟩
    by_cases h : ∃ u, φ u = s(x, y) ∧ x ≠ y
    · obtain ⟨u, hu, hxy⟩ := h
      exact ⟨u, fun t => (b ^^ t, y), fun z => by simp [pairGraph_adj_of_eq z hu hxy]⟩
    · refine ⟨Classical.arbitrary U, fun _ => (b, y), fun z => ?_⟩
      have h1 : ¬(pairGraph φ z).Adj x y := fun h' => by
        obtain ⟨⟨u, -, hu⟩, hxy⟩ := pairGraph_adj.mp h'
        exact h ⟨u, hu, hxy⟩
      simp [h1]

variable [Fintype U] [Fintype α] [DecidableEq α]

/-- If no `φ u` is a loop, then the number of edges of the graph is the Hamming weight of `z`. -/
theorem card_edges_pairGraph {φ : U ↪ Sym2 α} (hφ : ∀ u, ¬(φ u).IsDiag) (z : U → Bool) :
    #(edges (pairGraph φ z)) = hw z := by
  have h : edges (pairGraph φ z) = (ones z).map φ := by
    ext e
    induction e with | _ a b
    rw [mem_edges, pairGraph_adj, mem_map]
    simp only [ones, mem_filter, mem_univ, true_and]
    refine and_iff_left_of_imp ?_
    rintro ⟨u, -, hu⟩ rfl
    exact hφ u (by simp [hu])
  rw [h, card_map, hw]

end ExactKCut
