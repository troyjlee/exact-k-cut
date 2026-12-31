import ExactKCut.Proofs.Switching
import ExactKCut.Proofs.ThreeSingletons

/-!
# Theorem 20 and Corollary 21: quantum lower bounds for dense graphs

The hard graphs are those of the manuscript, for `k ≥ 2`, `t = 4k` and strings `x` of `t²` bits, of
which `|x|` are ones, where `|x|` is `k` or `k - 1`:

* `H_x` consists of two cliques on `2t` vertices each, in which `|x|` edges are switched. The cut
  between the cliques is a minimum cut, so `λ₂(H_x) = 2|x|`.
* `G_x` is `H_x` with a clique `J` on `2k` vertices attached by a bridge, and
  `λ₃(G_x) = min (λ₂(H_x) + 1) (2k)`. Every minimum 3-cut splits `J` if `|x| = k`, and none does if
  `|x| = k - 1`.

So `λ₂(H_x)`, `λ₃(G_x)`, every minimum 3-cut of `G_x` and its set of crossing edges all tell the two
weights apart, and this takes `Ω(√(k t²)) = Ω(n^{3/2})` queries (`quantumNeeds_of_weight`).
Corollary 21 is a known result; `docs/PAPER_CORRESPONDENCE.md` has the references.

The analysis of the 3-partitions is shorter than in the manuscript, which distinguishes cases by the
numbers of parts that meet `H_x` and `J`. Of three parts, two meet `H_x` or two meet `J`; say that
they contain the vertices `u` and `v`. Each of the two separates `u` from `v`, and the boundary of
the third part is not empty. The boundaries count every crossing edge twice, so the partition costs
more than the least size of a cut that separates `u` from `v` (`lt_cost_of_ne`).
-/

namespace ExactKCut

open Finset Checks QuantumQueryProblems.MinimumCut.Lower
open scoped Classical

/-! ## Cuts and connectivity

Here a cut is a set `S` of vertices with `v ∈ S` and `w ∉ S` for some vertices `v` and `w`. -/

section cuts

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- In a connected graph every cut has an edge. -/
theorem cutSize_pos (hG : G.Connected) {S : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∉ S) :
    0 < cutSize G S := by
  obtain ⟨a, b, hab, hne⟩ := exists_adj_ne hG (fun u => u ∈ S) (u := v) (v := w) (by simp [hv, hw])
  refine card_pos.mpr ⟨s(a, b), (mem_between G).mpr ⟨hab, ?_⟩⟩
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp_all

/-- A graph with at least one vertex, in which every cut has an edge, is connected. -/
theorem connected_of_cutSize_pos [Nonempty V]
    (h : ∀ (S : Finset V) (v w : V), v ∈ S → w ∉ S → 0 < cutSize G S) : G.Connected := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine SimpleGraph.connected_iff_exists_forall_reachable G |>.mpr ⟨v, fun w => ?_⟩
  by_contra hw
  obtain ⟨e, he⟩ := card_pos.mp (h {u | G.Reachable v u} v w (by simp) (by simpa using hw))
  induction e with | _ a b
  obtain ⟨hab, h'⟩ := (mem_between G).mp he
  simp only [mem_filter_univ, mem_compl] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (h1.trans hab.reachable)
  · exact h2 (h1.trans hab.symm.reachable)

variable (G) in
/-- No cut is smaller than `λ₂`. -/
theorem minKCut_two_le_cutSize {S : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∉ S) :
    minKCut G 2 ≤ cutSize G S := by
  let P : KPartition V 2 := ⟨fun u => if u ∈ S then 0 else 1, fun i => by
    fin_cases i
    · exact ⟨v, by simp [hv]⟩
    · exact ⟨w, by simp [hw]⟩⟩
  have hP : P.part 0 = S := by
    ext u
    simp [P]
  rw [← hP, ← cost_two]
  exact minKCut_le G P

/-- If no cut is smaller than the cut `S₀`, then `λ₂` is the size of `S₀`. -/
theorem minKCut_two_eq {S₀ : Finset V} {v₀ w₀ : V} (hv₀ : v₀ ∈ S₀) (hw₀ : w₀ ∉ S₀)
    (h : ∀ (S : Finset V) (v w : V), v ∈ S → w ∉ S → cutSize G S₀ ≤ cutSize G S) :
    minKCut G 2 = cutSize G S₀ := by
  refine le_antisymm (minKCut_two_le_cutSize G hv₀ hw₀) ?_
  have : Nonempty (KPartition V 2) := (nonempty_kPartition_iff (by norm_num)).mpr
    (Fintype.one_lt_card_iff.mpr ⟨v₀, w₀, fun h => hw₀ (h ▸ hv₀)⟩)
  obtain ⟨P, -, hP⟩ := exists_isMinKCut (G := G) (k := 2)
  rw [← hP, cost_two G P 0]
  obtain ⟨v, hv⟩ := P.surj 0
  obtain ⟨w, hw⟩ := P.surj 1
  exact h _ v w (by simpa using hv) (by simp [hw])

/-- In a connected graph let every cut that separates `x` from `y` have at least `l` edges. Then
every partition into three parts that separates `x` from `y` costs more than `l`. -/
theorem lt_cost_of_ne (hG : G.Connected) {P : KPartition V 3} {x y : V} {l : ℕ}
    (hxy : P.label x ≠ P.label y) (hl : ∀ S : Finset V, x ∈ S → y ∉ S → l ≤ cutSize G S) :
    l < cost G P := by
  have h1 : l ≤ cutSize G (P.part (P.label x)) := hl _ (by simp) (by simpa using hxy.symm)
  have h2 : l ≤ cutSize G (P.part (P.label y)) := by
    rw [← cutSize_compl]
    exact hl _ (by simpa using hxy) (by simp)
  have h3 (i : Fin 3) : 0 < cutSize G (P.part i) := by
    obtain ⟨v, hv⟩ := P.surj i
    obtain ⟨w, hw⟩ := P.surj (i + 1)
    exact cutSize_pos hG (v := v) (w := w) (by simpa using hv) (by simp [hw])
  have h4 := two_mul_cost G P
  rw [Fin.sum_univ_three] at h4
  have h5 := h3 0
  have h6 := h3 1
  have h7 := h3 2
  generalize P.label x = i at hxy h1
  generalize P.label y = j at hxy h2
  fin_cases i <;> fin_cases j <;> simp at hxy h1 h2 <;> omega

/-- A graph that contains a clique on `a` vertices has degree sum at least `a (a - 1)`. -/
theorem card_mul_le_sum_deg {α : Type} [Fintype α] [DecidableEq α] (φ : α ↪ V)
    (hφ : ∀ u v, u ≠ v → G.Adj (φ u) (φ v)) :
    Fintype.card α * (Fintype.card α - 1) ≤ ∑ v, deg G v := by
  have h (u : α) : Fintype.card α - 1 ≤ deg G (φ u) := by
    rw [deg_eq_degIn, degIn, ← card_univ, ← card_erase_of_mem (mem_univ u), ← card_map φ]
    refine card_le_card fun w hw => ?_
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    simpa using hφ u v (ne_of_mem_erase hv).symm
  calc _ ≤ ∑ u, deg G (φ u) := by simpa using card_nsmul_le_sum univ _ _ fun u _ => h u
    _ = ∑ v ∈ univ.map φ, deg G v := (sum_map _ _ _).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

end cuts

/-! ## A clique attached by a bridge -/

section addClique

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {H : SimpleGraph V}
  (v₀ : V) (r₀ : W)

/-- Attach a clique by a bridge to a connected graph `H`. A partition of the new graph into three
parts that splits `H` costs at least `λ₂(H) + 1`. -/
theorem lt_cost_of_split_left (hH : H.Connected) {P : KPartition (V ⊕ W) 3} {x y : V}
    (h : P.label (.inl x) ≠ P.label (.inl y)) : minKCut H 2 < cost (addClique H v₀ r₀) P :=
  lt_cost_of_ne (connected_addClique v₀ r₀ hH) h fun S hx hy => by
    rw [cutSize_addClique]
    exact (minKCut_two_le_cutSize H (v := x) (w := y) (by simpa) (by simpa)).trans
      (Nat.le_add_right _ _)

/-- Attach a clique on `W` by a bridge to a connected graph `H`. A partition of the new graph into
three parts that splits the clique costs at least `|W|`. -/
theorem card_le_cost_of_split_right (hH : H.Connected) {P : KPartition (V ⊕ W) 3} {r s : W}
    (h : P.label (.inr r) ≠ P.label (.inr s)) :
    Fintype.card W ≤ cost (addClique H v₀ r₀) P := by
  have := lt_cost_of_ne (connected_addClique v₀ r₀ hH) h (l := Fintype.card W - 1)
    fun S hr hs => by
      have := card_le_cutSize_add (G := addClique H v₀ r₀) Function.Embedding.inr ⊥
        (fun _ _ h _ => (addClique_inr_inr H v₀ r₀).mpr h) hr hs
      rw [edges_bot, card_empty] at this
      omega
  omega

/-- **Equation `eq:bridge-min3`.** Attach a clique on `W` by a bridge to a connected graph `H`,
where both have at least two vertices. The new graph has `λ₃ = min (λ₂(H) + 1) |W|`. -/
theorem minKCut_three_addClique [Nontrivial V] [Nontrivial W] (hH : H.Connected) :
    minKCut (addClique H v₀ r₀) 3 = min (minKCut H 2 + 1) (Fintype.card W) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · -- split `H` along a minimum cut
    have : Nonempty (KPartition V 2) :=
      (nonempty_kPartition_iff (by norm_num)).mpr Fintype.one_lt_card
    obtain ⟨Q, -, hQ⟩ := exists_isMinKCut (G := H) (k := 2)
    rw [← hQ]
    exact (minKCut_le _ _).trans (cost_extend_le H v₀ r₀ Q)
  · -- isolate a vertex `u ≠ r₀` of the clique
    obtain ⟨u, hu⟩ := exists_ne r₀
    let P : KPartition (V ⊕ W) 3 := ⟨Sum.elim (fun _ => 0) fun r => if r = u then 1 else 2, by
      intro i
      fin_cases i
      · exact ⟨.inl v₀, rfl⟩
      · exact ⟨.inr u, by simp⟩
      · exact ⟨.inr r₀, by simp [hu.symm]⟩⟩
    refine (minKCut_le _ P).trans ((card_le_card (t := insert s(.inl v₀, .inr r₀)
      ((univ.erase u).image fun r => s(.inr u, .inr r))) fun e he => ?_).trans
        ((card_insert_le _ _).trans ?_))
    · induction e with | _ a b
      obtain ⟨hab, hne⟩ := (mem_crossing _).mp he
      rcases a with a | a <;> rcases b with b | b
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := (addClique_inl_inr H v₀ r₀).mp hab
        exact mem_insert_self _ _
      · obtain ⟨rfl, rfl⟩ := (addClique_inl_inr H v₀ r₀).mp hab.symm
        rw [Sym2.eq_swap]
        exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_image.mpr ?_)
        by_cases ha : a = u
        · subst ha
          exact ⟨b, by simpa using ((addClique_inr_inr H v₀ r₀).mp hab).symm, rfl⟩
        · by_cases hb : b = u
          · subst hb
            exact ⟨a, by simpa using ha, Sym2.eq_swap⟩
          · simp [P, ha, hb] at hne
    · refine (Nat.add_le_add_right card_image_le 1).trans ?_
      rw [card_erase_of_mem (mem_univ u), card_univ]
      have := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
  · have : Nonempty (KPartition (V ⊕ W) 3) := (nonempty_kPartition_iff (by norm_num)).mpr (by
      have := Fintype.one_lt_card (α := V)
      have := Fintype.one_lt_card (α := W)
      rw [Fintype.card_sum]
      omega)
    obtain ⟨P, -, hP⟩ := exists_isMinKCut (G := addClique H v₀ r₀) (k := 3)
    rw [← hP]
    rcases P.exists_split with ⟨x, y, h⟩ | ⟨r, s, h⟩
    · exact (min_le_left _ _).trans (lt_cost_of_split_left v₀ r₀ hH h)
    · exact (min_le_right _ _).trans (card_le_cost_of_split_right v₀ r₀ hH h)

/-- Attach a clique on `W` by a bridge to a connected graph `H`, where both have at least two
vertices. If `|W| ≤ λ₂(H)`, then every minimum 3-cut of the new graph splits the clique. If
`|W| ≥ λ₂(H) + 2`, then none does. -/
theorem split_right_iff [Nontrivial V] [Nontrivial W] (hH : H.Connected)
    (hW : Fintype.card W ≠ minKCut H 2 + 1) {P : KPartition (V ⊕ W) 3}
    (hP : IsMinKCut (addClique H v₀ r₀) P) :
    (∃ r s, P.label (.inr r) ≠ P.label (.inr s)) ↔ Fintype.card W ≤ minKCut H 2 := by
  have h1 := (isMinKCut_iff _ P).mp hP
  rw [minKCut_three_addClique v₀ r₀ hH] at h1
  constructor
  · rintro ⟨r, s, h⟩
    have := card_le_cost_of_split_right v₀ r₀ hH h
    omega
  · intro h
    refine P.exists_split.resolve_left ?_
    rintro ⟨x, y, h'⟩
    have := lt_cost_of_split_left v₀ r₀ hH h'
    omega

end addClique

/-! ## Two cliques with switched edges -/

section twoCliques

variable {α : Type} [Fintype α] [DecidableEq α] {F : SimpleGraph α}

/-- Each switched edge gives two edges between the two copies of the clique. -/
theorem cutSize_copy (a : Bool) :
    cutSize (twoCopies ⊤ F) ({v | v.1 = a} : Finset (Bool × α)) = 2 * #(edges F) := by
  have h (u : α) :
      degIn (twoCopies ⊤ F) (a, u) ({v | v.1 = a} : Finset (Bool × α))ᶜ = deg F u := by
    rw [deg_eq_degIn, degIn, degIn, ← card_map (Function.Embedding.sectR (!a) α)]
    congr 1
    ext ⟨b, v⟩
    have : F.Adj u v → u ≠ v := fun h => h.ne
    cases a <;> cases b <;> simp [twoCopies] <;> tauto
  rw [cutSize_eq_sum, ← sum_deg, ← sum_congr rfl fun u _ => h u]
  rw [show ({v | v.1 = a} : Finset (Bool × α)) = univ.map (Function.Embedding.sectR a α) by
    ext ⟨b, v⟩
    simp [eq_comm], sum_map]
  rfl

/-- If fewer than `|α| / 3` edges are switched, then no cut is smaller than the cut between the two
copies of the clique. -/
theorem two_mul_le_cutSize (hF : 3 * #(edges F) < Fintype.card α) {S : Finset (Bool × α)}
    {v w : Bool × α} (hv : v ∈ S) (hw : w ∉ S) :
    2 * #(edges F) ≤ cutSize (twoCopies ⊤ F) S := by
  by_cases h : ∃ a x y, (a, x) ∈ S ∧ (a, y) ∉ S
  · -- `S` splits a copy of the clique
    obtain ⟨a, x, y, hx, hy⟩ := h
    have := card_le_cutSize_add (G := twoCopies ⊤ F) (Function.Embedding.sectR a α) F
      (fun u v huv h => ⟨huv, by simpa using h⟩) hx hy
    omega
  · -- `S` is one of the copies
    push Not at h
    obtain ⟨a, x⟩ := v
    obtain ⟨b, y⟩ := w
    have hab : b ≠ a := by
      rintro rfl
      exact hw (h b x y hv)
    have hS : S = ({u | u.1 = a} : Finset (Bool × α)) := by
      ext ⟨c, z⟩
      rw [mem_filter_univ]
      constructor
      · intro hc
        by_contra hca
        have : c = b := by cases a <;> cases b <;> cases c <;> simp_all
        subst this
        exact hw (h c z y hc)
      · rintro rfl
        exact h c x z hv
    rw [hS, cutSize_copy]

/-- If at least one edge and fewer than `|α| / 3` edges are switched, then the graph is connected,
and `λ₂` is twice the number of switched edges. -/
theorem connected_twoCliques (h1 : 1 ≤ #(edges F)) (h2 : 3 * #(edges F) < Fintype.card α) :
    (twoCopies ⊤ F).Connected ∧ minKCut (twoCopies ⊤ F) 2 = 2 * #(edges F) := by
  obtain ⟨u⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_, ?_⟩
  · have : Nonempty (Bool × α) := ⟨(false, u)⟩
    exact connected_of_cutSize_pos fun S v w hv hw =>
      lt_of_lt_of_le (by omega) (two_mul_le_cutSize h2 hv hw)
  · rw [← cutSize_copy false]
    refine minKCut_two_eq (v₀ := (false, u)) (w₀ := (true, u)) (by simp) (by simp)
      fun S v w hv hw => ?_
    rw [cutSize_copy]
    exact two_mul_le_cutSize h2 hv hw

end twoCliques

/-! ## The hard inputs -/

/-- The pairs `a⁰ᵢ a¹ⱼ`, written `s(inl i, inr j)`: the edges of the clique that may be switched. -/
def switchable (t : ℕ) : Fin t × Fin t ↪ Sym2 (Fin t ⊕ Fin t) :=
  ⟨fun p => s(.inl p.1, .inr p.2), fun p q h => by
    simpa [Sym2.eq_iff, Prod.ext_iff] using h⟩

/-- The manuscript's graph `H_x`: two cliques on `2t` vertices each, in which the edges `a⁰ᵢ a¹ⱼ`
with `x_{ij} = 1` are switched. The manuscript's vertices `a⁰ᵢ`, `a¹ⱼ`, `b¹ᵢ` and `b⁰ⱼ` are
`(false, inl i)`, `(false, inr j)`, `(true, inl i)` and `(true, inr j)`. -/
def switchedCliques (t : ℕ) (x : Fin t × Fin t → Bool) : SimpleGraph (Bool × (Fin t ⊕ Fin t)) :=
  twoCopies ⊤ (pairGraph (switchable t) x)

theorem card_edges_switched {t : ℕ} (x : Fin t × Fin t → Bool) :
    #(edges (pairGraph (switchable t) x)) = hw x :=
  card_edges_pairGraph (fun _ h => Sum.inl_ne_inr (Sym2.mk_isDiag_iff.mp h)) x

/-- **Equation `eq:Hx-mincut`.** If `1 ≤ |x| < 2t/3`, then `H_x` is connected, and
`λ₂(H_x) = 2|x|`. -/
theorem minKCut_switchedCliques {t : ℕ} {x : Fin t × Fin t → Bool} (h1 : 1 ≤ hw x)
    (h2 : 3 * hw x < 2 * t) :
    (switchedCliques t x).Connected ∧ minKCut (switchedCliques t x) 2 = 2 * hw x := by
  have h := connected_twoCliques (F := pairGraph (switchable t) x)
  rw [card_edges_switched] at h
  exact h h1 (by simpa [two_mul] using h2)

/-- The bound of `quantumNeeds_of_weight` for `(4k)²` bits, in terms of a number `n ≤ 18k` of
vertices. -/
theorem le_sqrt_weight {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ 18 * k) :
    1 / 1000 * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      √(k * (Fintype.card (Fin (4 * k) × Fin (4 * k)) + 1 - k : ℕ)) / 36 := by
  rw [Fintype.card_prod, Fintype.card_fin, le_div_iff₀ (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast]
    norm_num
  have h2 : (n : ℝ) ^ 3 ≤ (18 * k) ^ 3 := by
    gcongr
    exact_mod_cast hn
  have h3 : k ≤ 4 * k * (4 * k) + 1 := by nlinarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.cast_sub h3]
  push_cast
  calc _ = (36 / 1000) ^ 2 * ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by ring
    _ ≤ (36 / 1000) ^ 2 * (18 * k) ^ 3 := by rw [h1]; gcongr
    _ ≤ _ := by nlinarith [pow_pos (zero_lt_one.trans_le hk') 2]

/-- **The reduction.** Let `k ≥ 2` and `t = 4k`. Let the graphs `G x` on `n ≤ 18k` vertices contain
the graphs `H_x` (in the same place `φ` for all `x`), have adjacency arrays in which each entry
depends on at most one bit of `x`, and be connected if `|x|` is `k` or `k - 1`. Name the vertices by
`e`. Then there are degrees `d` with sum at least `n²/1000` such that the following holds. If a
function `dec` tells `|x| = k` from `|x| = k - 1` for every good output on `G x`, then the task
needs `n^{3/2}/1000` queries on the connected graphs with degrees `d`. -/
theorem exists_dense_inputs {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ 18 * k) {V : Type}
    {G : (Fin (4 * k) × Fin (4 * k) → Bool) → SimpleGraph V} (hG : OneBitArrays G) (e : V ≃ Fin n)
    (φ : Bool × (Fin (4 * k) ⊕ Fin (4 * k)) ↪ V)
    (hφ : ∀ x u v, (switchedCliques (4 * k) x).Adj u v → (G x).Adj (φ u) (φ v))
    (hconn : ∀ x, hw x = k ∨ hw x + 1 = k → (G x).Connected) :
    ∃ d : Fin n → ℕ, 1 / 1000 * (n : ℝ) ^ 2 ≤ (∑ v, d v : ℕ) ∧
      ∀ {O : Type} (Good : SimpleGraph (Fin n) → O → Prop) (dec : O → Bool),
        (∀ x, hw x = k ∨ hw x + 1 = k → ∀ o, Good ((G x).map e) o →
          (dec o = true ↔ hw x = k)) →
        QuantumNeeds {I : ArrayInput n d | I.graph.Connected} ArrayInput.read
          (fun I => Good I.graph) (1 / 1000 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨d, I, hI, hloc⟩ := hG.exists_inputs e
  refine ⟨d, ?_, fun Good dec h q hq => (le_sqrt_weight (by omega) hn).trans
    (quantumNeeds_of_weight I hloc ?_ dec (fun x hx => ⟨?_, fun o ho => ?_⟩) q hq)⟩
  · -- for `x = 0` the graph contains a clique on `2t` vertices
    have h0 {u v} (huv : u ≠ v) :
        (switchedCliques (4 * k) fun _ => false).Adj (false, u) (false, v) :=
      ⟨huv, by simp [pairGraph_adj]⟩
    have h1 := card_mul_le_sum_deg (G := (I fun _ => false).graph)
      ((Function.Embedding.sectR false _).trans (φ.trans e.toEmbedding)) fun u v huv => by
        rw [hI]
        exact (SimpleGraph.map_adj_apply (f := e.toEmbedding)).mpr (hφ _ _ _ (h0 huv))
    rw [deg_graph, Fintype.card_sum, Fintype.card_fin] at h1
    have h2 : (n : ℝ) ≤ 18 * k := by exact_mod_cast hn
    have h3 : ((4 * k + 4 * k) * (k + 1) : ℝ) ≤ (∑ v, d v : ℕ) := by
      exact_mod_cast (Nat.mul_le_mul_left _ (by omega)).trans h1
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  · rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · rw [Set.mem_ofPred_eq, hI]
    exact (connected_map_equiv e).mpr (hconn x hx)
  · rw [hI] at ho
    exact h x hx o ho

/-- **Corollary 21** (`cor:quantum-mincut-dense`). The hard graphs are `H_x`. -/
theorem quantum_mincut_dense : Statement.quantum_mincut_dense := by
  refine ⟨1 / 1000, by norm_num, fun n₀ => ?_⟩
  obtain ⟨k, hk, hkn⟩ : ∃ k, 2 ≤ k ∧ n₀ ≤ k := ⟨n₀ + 2, by omega, by omega⟩
  have : NeZero (4 * k) := ⟨by omega⟩
  have hH (x : Fin (4 * k) × Fin (4 * k) → Bool) (hx : hw x = k ∨ hw x + 1 = k) :=
    minKCut_switchedCliques (x := x) (by omega) (by omega)
  let e : Bool × (Fin (4 * k) ⊕ Fin (4 * k)) ≃ Fin (16 * k) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin]
    ring)
  obtain ⟨d, hd, h⟩ := exists_dense_inputs (n := 16 * k) hk (by omega)
    (oneBitArrays_twoCopies ⊤ (switchable (4 * k))) e (.refl _) (fun _ _ _ h => h)
    fun x hx => (hH x hx).1
  refine ⟨16 * k, by omega, d, _, hd, fun _ hI => hI,
    h (fun G v => v = minKCut G 2) (fun v => decide (v = 2 * k)) fun x hx v hv => ?_⟩
  rw [decide_eq_true_iff, hv, minKCut_map_equiv]
  have := (hH x hx).2
  rw [switchedCliques] at this
  omega

/-- **Theorem 20** (`thm:quantum-dense-lb`). The hard graphs are the manuscript's `G_x`: the graph
`H_x` with a clique on `2k` vertices attached by a bridge. -/
theorem quantum_dense_lb : Statement.quantum_dense_lb := by
  refine ⟨1 / 1000, by norm_num, fun n₀ => ?_⟩
  obtain ⟨k, hk, hkn⟩ : ∃ k, 2 ≤ k ∧ n₀ ≤ k := ⟨n₀ + 2, by omega, by omega⟩
  have : NeZero (4 * k) := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have hH (x : Fin (4 * k) × Fin (4 * k) → Bool) (hx : hw x = k ∨ hw x + 1 = k) :=
    minKCut_switchedCliques (x := x) (by omega) (by omega)
  let e : (Bool × (Fin (4 * k) ⊕ Fin (4 * k))) ⊕ Fin (2 * k) ≃ Fin (18 * k) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin]
      ring)
  let v₀ : Bool × (Fin (4 * k) ⊕ Fin (4 * k)) := (false, .inl 0)
  let r₀ : Fin (2 * k) := 0
  have : Nontrivial (Fin (2 * k)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nontrivial (Bool × (Fin (4 * k) ⊕ Fin (4 * k))) :=
    ⟨(false, .inl 0), (true, .inl 0), by simp⟩
  obtain ⟨d, hd, h⟩ := exists_dense_inputs (n := 18 * k) hk le_rfl
    ((oneBitArrays_twoCopies ⊤ (switchable (4 * k))).sup (P := pendant v₀ r₀) (by simp [pendant]))
    e Function.Embedding.inl (fun x _ _ => (addClique_inl_inl (switchedCliques _ x) v₀ r₀).mpr)
    fun x hx => connected_addClique v₀ r₀ (hH x hx).1
  have hsplit (x) (hx : hw x = k ∨ hw x + 1 = k) (P : KPartition (Fin (18 * k)) 3)
      (hP : IsMinKCut ((addClique (switchedCliques _ x) v₀ r₀).map e) P) :
      (∃ r s, P.label (e (.inr r)) ≠ P.label (e (.inr s))) ↔ hw x = k := by
    have hP' : IsMinKCut (addClique (switchedCliques _ x) v₀ r₀)
        ((KPartition.rename e).symm P) := by
      rw [isMinKCut_iff, ← cost_rename e, Equiv.apply_symm_apply, (isMinKCut_iff _ P).mp hP,
        minKCut_map_equiv]
    have h1 := split_right_iff v₀ r₀ (hH x hx).1 (by rw [(hH x hx).2, Fintype.card_fin]; omega) hP'
    rw [(hH x hx).2, Fintype.card_fin] at h1
    exact h1.trans (by omega)
  refine ⟨18 * k, by omega, d, _, hd, fun _ hI => hI,
    h (fun G v => v = minKCut G 3) (fun v => decide (v = 2 * k)) fun x hx v hv => ?_,
    h (fun G P => IsMinKCut G P)
      (fun P => decide (∃ r s, P.label (e (.inr r)) ≠ P.label (e (.inr s)))) fun x hx P hP => ?_,
    h (fun G F => ∃ P : KPartition (Fin (18 * k)) 3, IsMinKCut G P ∧ F = crossing G P)
      (fun F => decide (∃ r s, s(e (.inr r), e (.inr s)) ∈ F)) fun x hx F hF => ?_⟩
  · rw [decide_eq_true_iff, hv]
    change minKCut ((addClique (switchedCliques _ x) v₀ r₀).map e) 3 = 2 * k ↔ _
    rw [minKCut_map_equiv, minKCut_three_addClique v₀ r₀ (hH x hx).1, (hH x hx).2,
      Fintype.card_fin]
    omega
  · rw [decide_eq_true_iff]
    exact hsplit x hx P hP
  · obtain ⟨P, hP, rfl⟩ := hF
    rw [decide_eq_true_iff, ← hsplit x hx P hP]
    refine exists_congr fun r => exists_congr fun s =>
      (mem_crossing _).trans (and_iff_right_of_imp fun h => ?_)
    exact (SimpleGraph.map_adj_apply (f := e.toEmbedding)).mpr
      ((addClique_inr_inr _ v₀ r₀).mpr fun hrs => h (by rw [hrs]))

end ExactKCut
