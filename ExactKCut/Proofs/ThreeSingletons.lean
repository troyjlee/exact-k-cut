import ExactKCut.Proofs.LiGadget
import ExactKCut.Proofs.LowerBound
import ExactKCut.Proofs.Reconstruction

/-!
# Corollary 28: hardness with exactly three singleton parts

For `k = 4` the base graph of Li's gadget is `Γ_t(x, y)` together with a public path on three more
vertices, `p` vertices in all. If `Γ_t(x, y)` has a triangle, then isolating its vertices is
optimal, with value `3p - 3`. Otherwise isolating the vertices of the path is optimal, with value
`3p - 2`.

For `k > 4` the paper joins `k - 4` large public cliques to this graph, each by one bridge. Here
they are attached one at a time. Each of them raises the number of parts by one and the optimal
value by one, and is a new part of an optimal partition.
-/

namespace ExactKCut

open Finset Checks
open scoped Classical

/-! ## Merging two parts -/

/-- In a connected graph, a function that is not constant differs at the ends of some edge. -/
theorem exists_adj_ne {V α : Type} {G : SimpleGraph V} (hG : G.Connected) (f : V → α) {u v : V}
    (h : f u ≠ f v) : ∃ a b, G.Adj a b ∧ f a ≠ f b := by
  by_contra! hn
  obtain ⟨p⟩ := hG.preconnected u v
  induction p with
  | nil => exact h rfl
  | cons hadj _ ih => exact ih fun h' => h ((hn _ _ hadj).trans h')

/-- **Merging two parts.** Let the edge `ab` of `G'` cross the `(k+1)`-partition `P`. Let `G` be a
subgraph of `G'` whose vertices meet every part, except possibly the part of `a`. Merging the parts
of `a` and `b` gives a `k`-partition of `G` that cuts fewer edges. -/
theorem exists_merge {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {k : ℕ} {G : SimpleGraph V} {G' : SimpleGraph V'} (ι : V ↪ V')
    (hG : ∀ u v, G.Adj u v → G'.Adj (ι u) (ι v)) (P : KPartition V' (k + 1)) {a b : V'}
    (hab : G'.Adj a b) (hne : P.label a ≠ P.label b)
    (hP : ∀ i ≠ P.label a, ∃ v, P.label (ι v) = i) :
    ∃ Q : KPartition V k, cost G Q + 1 ≤ cost G' P := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
  -- the new labels: `g` maps the labels of `a` and `b` to `j`, and is injective otherwise
  set g : Fin (k + 1) → Fin k := fun i => (finSuccEquiv' (P.label a) i).getD j with hg
  have hga : g (P.label a) = j := by simp [hg]
  have hgi (i) : g ((P.label a).succAbove i) = i := by simp [hg]
  have hgb : g (P.label b) = j := by rw [← hj, hgi]
  refine ⟨⟨fun v => g (P.label (ι v)), fun i => ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := hP _ (Fin.succAbove_ne _ i)
    exact ⟨v, (congrArg g hv).trans (hgi i)⟩
  · rw [cost, ← card_map ι.sym2Map, cost,
      ← card_erase_add_one ((mem_crossing _).mpr ⟨hab, hne⟩)]
    refine Nat.add_le_add_right (card_le_card fun e he => ?_) 1
    obtain ⟨e', he', rfl⟩ := mem_map.mp he
    induction e' with | _ u v
    obtain ⟨huv, h⟩ := (mem_crossing _).mp he'
    refine mem_erase.mpr ⟨fun heq => h ?_, (mem_crossing _).mpr
      ⟨hG u v huv, fun h' => h (congrArg g h')⟩⟩
    change g (P.label (ι u)) = g (P.label (ι v))
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hga, hgb]
    · rw [h1, h2, hga, hgb]

/-! ## Attaching a clique by a bridge -/

section addClique

variable {V W : Type} (G : SimpleGraph V) (v₀ : V) (r₀ : W)

/-- The new edges: a clique on `W`, and the bridge `v₀ r₀`. -/
def pendant : SimpleGraph (V ⊕ W) :=
  SimpleGraph.fromRel fun
    | .inr _, .inr _ => True
    | .inl v, .inr r => v = v₀ ∧ r = r₀
    | _, _ => False

/-- The graph `G` with a clique on `W` attached by the bridge `v₀ r₀`. -/
def addClique : SimpleGraph (V ⊕ W) := G.map Function.Embedding.inl ⊔ pendant v₀ r₀

theorem addClique_inl_inl {u v : V} : (addClique G v₀ r₀).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  simp [addClique, pendant]

theorem addClique_inr_inr {r s : W} : (addClique G v₀ r₀).Adj (.inr r) (.inr s) ↔ r ≠ s := by
  simp [addClique, pendant]

theorem addClique_inl_inr {v : V} {r : W} :
    (addClique G v₀ r₀).Adj (.inl v) (.inr r) ↔ v = v₀ ∧ r = r₀ := by
  simp [addClique, pendant]

variable {G} in
theorem connected_addClique (hG : G.Connected) : (addClique G v₀ r₀).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl v₀, ?_⟩
  rintro (v | r)
  · exact (hG.preconnected v₀ v).map ⟨Sum.inl, fun h => (addClique_inl_inl G v₀ r₀).mpr h⟩
  · have h : (addClique G v₀ r₀).Reachable (.inl v₀) (.inr r₀) :=
      ((addClique_inl_inr G v₀ r₀).mpr ⟨rfl, rfl⟩).reachable
    by_cases hr : r₀ = r
    · exact hr ▸ h
    · exact h.trans ((addClique_inr_inr G v₀ r₀).mpr hr).reachable

variable [Fintype V] [Fintype W] {k : ℕ}

/-- The partition `P` of `V`, with `W` as one more part. -/
def KPartition.extend (P : KPartition V k) : KPartition (V ⊕ W) (k + 1) where
  label := Sum.elim (fun v => (P.label v).castSucc) fun _ => Fin.last k
  surj i := by
    refine Fin.lastCases ⟨.inr r₀, rfl⟩ (fun j => ?_) i
    obtain ⟨v, hv⟩ := P.surj j
    exact ⟨.inl v, congrArg Fin.castSucc hv⟩

theorem card_singletons_extend (hW : 2 ≤ Fintype.card W) (P : KPartition V k) :
    #(P.extend r₀).singletons = #P.singletons := by
  have h1 (i : Fin k) : (P.extend r₀).part i.castSucc = (P.part i).map Function.Embedding.inl := by
    ext (v | r) <;> simp [KPartition.extend, (Fin.castSucc_ne_last _).symm]
  have h2 : (P.extend r₀).part (Fin.last k) = univ.map Function.Embedding.inr := by
    ext (v | r) <;> simp [KPartition.extend, Fin.castSucc_ne_last]
  have h : (P.extend r₀).singletons = P.singletons.map Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [KPartition.mem_singletons, h2, card_map, card_univ]
      simp only [mem_map, Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false, exists_false,
        iff_false]
      omega
    · rw [KPartition.mem_singletons, h1, card_map]
      simp
  rw [h, card_map]

variable [DecidableEq V] [DecidableEq W]

variable {G} in
/-- Let `k ≥ 1`, let `G` be connected, and let the new clique have at least `λ_k(G) + 2` vertices.
Then every `(k+1)`-partition of the new graph costs more than `λ_k(G)`. -/
theorem lt_cost_addClique (hG : G.Connected) (hk : 1 ≤ k)
    (hW : minKCut G k + 2 ≤ Fintype.card W) (P : KPartition (V ⊕ W) (k + 1)) :
    minKCut G k + 1 ≤ cost (addClique G v₀ r₀) P := by
  by_cases hsplit : ∀ r, P.label (.inr r) = P.label (.inr r₀)
  swap
  · -- the partition splits the new clique
    push Not at hsplit
    obtain ⟨r, hr⟩ := hsplit
    have := card_le_cost_add_one (fun _ _ => addClique_inr_inr G v₀ r₀) P hr
    omega
  -- otherwise merging two parts gives a `k`-partition of `G`
  suffices h : ∃ a b, (addClique G v₀ r₀).Adj a b ∧ P.label a ≠ P.label b ∧
      ∀ i ≠ P.label a, ∃ v, P.label (.inl v) = i by
    obtain ⟨a, b, hab, hne, hP⟩ := h
    obtain ⟨Q, hQ⟩ := exists_merge (G := G) Function.Embedding.inl
      (fun _ _ => (addClique_inl_inl G v₀ r₀).mpr) P hab hne hP
    exact (Nat.add_le_add_right (minKCut_le G Q) 1).trans hQ
  by_cases h : ∃ v, P.label (.inl v) = P.label (.inr r₀)
  · -- every part meets `V`, and an edge of `G` crosses
    have hV (i) : ∃ v, P.label (.inl v) = i := by
      obtain ⟨v | r, rfl⟩ := P.surj i
      · exact ⟨v, rfl⟩
      · rw [hsplit r]
        exact h
    obtain ⟨u, hu⟩ := hV 0
    obtain ⟨v, hv⟩ := hV (Fin.last k)
    obtain ⟨a, b, hab, hne⟩ := exists_adj_ne hG (fun v => P.label (.inl v)) (u := u) (v := v) (by
      rw [hu, hv, ne_eq, Fin.ext_iff]
      simp
      omega)
    exact ⟨.inl a, .inl b, (addClique_inl_inl G v₀ r₀).mpr hab, hne, fun i _ => hV i⟩
  · -- the new clique is a part, and the bridge crosses
    push Not at h
    refine ⟨.inr r₀, .inl v₀, ((addClique_inl_inr G v₀ r₀).mpr ⟨rfl, rfl⟩).symm, (h v₀).symm,
      fun i hi => ?_⟩
    obtain ⟨v | r, rfl⟩ := P.surj i
    · exact ⟨v, rfl⟩
    · exact absurd (hsplit r) hi

theorem cost_extend_le (P : KPartition V k) :
    cost (addClique G v₀ r₀) (P.extend r₀) ≤ cost G P + 1 := by
  rw [cost, cost, ← card_map (Function.Embedding.inl (α := V) (β := W)).sym2Map]
  refine (card_le_card (t := insert s(.inl v₀, .inr r₀) _) fun e he => ?_).trans
    (card_insert_le _ _)
  induction e with | _ a b
  obtain ⟨hab, hne⟩ := (mem_crossing _).mp he
  rcases a with a | a <;> rcases b with b | b
  · exact mem_insert_of_mem (mem_map.mpr ⟨s(a, b), (mem_crossing _).mpr
      ⟨(addClique_inl_inl G v₀ r₀).mp hab, fun h => hne (congrArg Fin.castSucc h)⟩, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := (addClique_inl_inr G v₀ r₀).mp hab
    exact mem_insert_self _ _
  · obtain ⟨rfl, rfl⟩ := (addClique_inl_inr G v₀ r₀).mp hab.symm
    rw [Sym2.eq_swap]
    exact mem_insert_self _ _
  · exact absurd rfl hne

variable {G} in
/-- **Attaching a clique.** Let `k ≥ 1`, let `G` be connected with a minimum `k`-cut `P` (so `G` has
at least `k` vertices), and let the new clique have at least `λ_k(G) + 2` vertices. Then `λ_{k+1}`
of the new graph is `λ_k(G) + 1`, and `P` with the new clique as one more part is a minimum
`(k+1)`-cut. -/
theorem minKCut_addClique (hG : G.Connected) (hk : 1 ≤ k)
    (hW : minKCut G k + 2 ≤ Fintype.card W) {P : KPartition V k} (hP : IsMinKCut G P) :
    minKCut (addClique G v₀ r₀) (k + 1) = minKCut G k + 1 ∧
      IsMinKCut (addClique G v₀ r₀) (P.extend r₀) := by
  have h1 := cost_extend_le G v₀ r₀ P
  rw [(isMinKCut_iff G P).mp hP] at h1
  have h2 : IsMinKCut (addClique G v₀ r₀) (P.extend r₀) := fun Q =>
    h1.trans (lt_cost_addClique v₀ r₀ hG hk hW Q)
  refine ⟨le_antisymm ?_ ?_, h2⟩
  · exact (minKCut_le _ _).trans h1
  · rw [← (isMinKCut_iff _ _).mp h2]
    exact lt_cost_addClique v₀ r₀ hG hk hW _

/-- The size of a cut is its size in `G` plus the number of new edges that it cuts. -/
theorem cutSize_addClique (S : Finset (V ⊕ W)) : cutSize (addClique G v₀ r₀) S =
    cutSize G {v | .inl v ∈ S} + cutSize (pendant v₀ r₀) S := by
  rw [addClique, cutSize_sup, cutSize_map]
  · rfl
  · rw [disjoint_iff_inf_le]
    rintro (u | r) (v | s) <;> simp [pendant]

/-- The new edges are public, so cut queries to the new graph are simulated. -/
theorem simulates_addClique {ι : Type} (G : ι → SimpleGraph V) :
    Simulates G fun i => addClique (G i) v₀ r₀ := by
  refine ⟨fun S => {v | .inl v ∈ S}, cutSize (pendant v₀ r₀), fun i S => ?_⟩
  dsimp only
  rw [cutSize_addClique]

end addClique

theorem Simulates.trans {ι U V W : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {H : ι → SimpleGraph U} {G : ι → SimpleGraph V}
    {G' : ι → SimpleGraph W} (h : Simulates H G) (h' : Simulates G G') : Simulates H G' := by
  obtain ⟨σ, f, h⟩ := h
  obtain ⟨σ', f', h'⟩ := h'
  exact ⟨fun S => σ (σ' S), fun S => f (σ' S) + f' S, fun i S => by rw [h', h, add_assoc]⟩

/-- **Attaching `q` cliques** with `R` vertices each. Let `k ≥ 1`, let the graphs `H i` be
connected, with minimum `k`-cuts that have exactly `s` singleton parts, and let
`R > λ_k(H i) + q`. The new graphs `G i` are connected, have minimum `(k+q)`-cuts with exactly `s`
singleton parts, and `λ_{k+q}(G i) = λ_k(H i) + q`. Their cut queries are simulated on the graphs
`H i`. -/
theorem exists_family {ι U : Type} [Nonempty ι] [Fintype U] [DecidableEq U] {k s R : ℕ}
    (hk : 1 ≤ k) {H : ι → SimpleGraph U}
    (hH : ∀ i, (H i).Connected ∧ ∃ P : KPartition U k, IsMinKCut (H i) P ∧ #P.singletons = s)
    (q : ℕ) (hR : ∀ i, minKCut (H i) k + q + 1 ≤ R) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ι → SimpleGraph V),
      Fintype.card V = Fintype.card U + q * R ∧ Simulates H G ∧
      ∀ i, (G i).Connected ∧ minKCut (G i) (k + q) = minKCut (H i) k + q ∧
        ∃ P : KPartition V (k + q), IsMinKCut (G i) P ∧ #P.singletons = s := by
  induction q with
  | zero => exact ⟨U, _, _, H, by simp, ⟨id, fun _ => 0, fun _ _ => rfl⟩,
      fun i => ⟨(hH i).1, rfl, (hH i).2⟩⟩
  | succ q ih =>
    obtain ⟨V, _, _, G, hV, hsim, hG⟩ := ih fun i => by have := hR i; omega
    obtain ⟨v₀⟩ := (hG (Classical.arbitrary ι)).1.nonempty
    have hR0 : 0 < R := by have := hR (Classical.arbitrary ι); omega
    refine ⟨V ⊕ Fin R, _, _, fun i => addClique (G i) v₀ ⟨0, hR0⟩, ?_,
      hsim.trans (simulates_addClique _ _ G), fun i => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin, hV]
      ring
    · obtain ⟨hconn, hval, P, hP, hs⟩ := hG i
      have hRi := hR i
      obtain ⟨h1, h2⟩ := minKCut_addClique v₀ (⟨0, hR0⟩ : Fin R) hconn (by omega)
        (by rw [hval, Fintype.card_fin]; omega) hP
      refine ⟨connected_addClique v₀ _ hconn, ?_, P.extend ⟨0, hR0⟩, h2, ?_⟩
      · rw [← add_assoc, h1, hval, add_assoc]
      · rw [card_singletons_extend _ (by rw [Fintype.card_fin]; omega), hs]

/-! ## The case `k = 4` -/

section path

variable {U V : Type} {φ : U ↪ V} {a b c : V}

/-- The public path `a b c`. -/
def path (a b c : V) : SimpleGraph V := SimpleGraph.fromEdgeSet {s(a, b), s(b, c)}

theorem path_adj {u v : V} : (path a b c).Adj u v ↔
    (u = a ∧ v = b ∨ u = b ∧ v = a ∨ u = b ∧ v = c ∨ u = c ∧ v = b) ∧ u ≠ v := by
  simp only [path, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff]
  tauto

/-- A path `a b c` with `a ≠ c`, outside the range of `φ`, does not create a triangle. -/
theorem cliqueFree_path_iff [Nonempty U] (G : SimpleGraph U) (hac : a ≠ c) (ha : a ∉ Set.range φ)
    (hb : b ∉ Set.range φ) (hc : c ∉ Set.range φ) :
    (path a b c ⊔ G.map φ).CliqueFree 3 ↔ G.CliqueFree 3 := by
  rw [← SimpleGraph.cliqueFree_map_iff (f := φ)]
  refine ⟨fun h => h.anti le_sup_right, fun h s hs => ?_⟩
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hG {x y : V} (h : (G.map φ).Adj x y) : x ∈ Set.range φ ∧ y ∈ Set.range φ := by
    obtain ⟨x', y', -, rfl, rfl⟩ := (SimpleGraph.map_adj φ G _ _).mp h
    exact ⟨⟨x', rfl⟩, y', rfl⟩
  have hE {x y : V} (h : (path a b c).Adj x y) : x ∉ Set.range φ ∧ y ∉ Set.range φ := by
    obtain ⟨h | h | h | h, -⟩ := path_adj.mp h <;> rw [h.1, h.2] <;> exact ⟨‹_›, ‹_›⟩
  rcases huv with huv | huv
  · rcases huw with huw | huw
    · rcases hvw with hvw | hvw
      · rw [path_adj] at huv huw hvw
        grind
      · exact (hE huv).2 (hG hvw).1
    · exact (hE huv).1 (hG huw).1
  · rcases huw with huw | huw
    · exact (hE huw).1 (hG huv).1
    · rcases hvw with hvw | hvw
      · exact (hE hvw).1 (hG huv).2
      · exact h {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)

end path

/-- **The case `k = 4`.** Let `t ≥ 1` and `M ≥ 16p`, and let the public path have three distinct
vertices outside `Γ_t(x, y)`. The gadget is connected and has a minimum `4`-cut with exactly three
singleton parts. Its value is `3p - 2` if `x` and `y` are disjoint, and `3p - 3` otherwise. -/
theorem gadget_path {t p M : ℕ} (hM : 4 ^ 2 * p ≤ M) {φ : Fin t ⊕ Fin t ⊕ Fin t ↪ Fin p}
    (ht : 0 < t) {a b c : Fin p} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∉ Set.range φ)
    (hb : b ∉ Set.range φ) (hc : c ∉ Set.range φ) (x y : Pairs t) :
    (gadget M (path a b c ⊔ (triangleGraph t x y).map φ)).Connected ∧
    (∃ P : KPartition (Fin p ⊕ Fin M) 4,
      IsMinKCut (gadget M (path a b c ⊔ (triangleGraph t x y).map φ)) P ∧ #P.singletons = 3) ∧
    minKCut (gadget M (path a b c ⊔ (triangleGraph t x y).map φ)) 4 +
      (if Disjoint x y then 2 else 3) = 3 * p := by
  set F := path a b c ⊔ (triangleGraph t x y).map φ with hF
  have hL : IsLiGadget (3 + 1) F (gadget M F) := isLiGadget_gadget (by norm_num) hM F
  have hne : Nonempty (Fin t ⊕ Fin t ⊕ Fin t) := ⟨.inl ⟨0, ht⟩⟩
  have hfree : F.CliqueFree 3 ↔ Disjoint x y :=
    (cliqueFree_path_iff _ hac ha hb hc).trans (triangleGraph_cliqueFree_iff x y)
  have hB : 1 ≤ Fintype.card (Fin p) := Fintype.card_pos_iff.mpr ⟨a⟩
  have hW : 2 ≤ Fintype.card (Fin M) := by
    rw [Fintype.card_fin] at hB ⊢
    omega
  have hbound := hL.le_cost (by norm_num) hB
  rw [Fintype.card_fin, show Nat.choose 3 2 = 3 from rfl] at hbound
  refine ⟨hL.connected (by norm_num) hB, ?_⟩
  split_ifs with h
  · -- no triangle: isolating the path is optimal
    obtain ⟨P, hP, h1⟩ :=
      hL.exists_isolating hW (card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
    have h2 : 2 ≤ #(edges F ∩ ({a, b, c} : Finset (Fin p)).sym2) := by
      rw [← card_pair (show s(a, b) ≠ s(b, c) by simp [hab, hac])]
      refine card_le_card fun e he => ?_
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_inter.mpr ⟨mem_edges.mpr (.inl (path_adj.mpr ⟨by simp, hab⟩)), by simp⟩
      · exact mem_inter.mpr ⟨mem_edges.mpr (.inl (path_adj.mpr ⟨by simp, hbc⟩)), by simp⟩
    rw [Fintype.card_fin] at h1
    have h3 (Q) : 3 * p + 1 ≤ cost (gadget M F) Q + 3 :=
      lt_of_le_of_ne (hbound Q).1 fun h' => (hbound Q).2 h'.symm (hfree.mpr h)
    have hmin : IsMinKCut (gadget M F) P := fun Q => by
      have := h3 Q
      omega
    have h4 : cost (gadget M F) P = minKCut (gadget M F) 4 := (isMinKCut_iff _ _).mp hmin
    have h5 := h3 P
    exact ⟨⟨P, hmin, hP⟩, by omega⟩
  · -- a triangle: isolating it is optimal
    obtain ⟨C, hC⟩ : ∃ C, F.IsNClique 3 C := by
      simpa [SimpleGraph.CliqueFree] using mt hfree.mp h
    obtain ⟨P, hP, h1⟩ := hL.exists_isolating_clique hW hC
    rw [Fintype.card_fin, show Nat.choose 3 2 = 3 from rfl] at h1
    have hmin : IsMinKCut (gadget M F) P := fun Q => by
      have := (hbound Q).1
      omega
    have h2 : cost (gadget M F) P = minKCut (gadget M F) 4 := (isMinKCut_iff _ _).mp hmin
    have h3 := (hbound P).1
    exact ⟨⟨P, hmin, hP⟩, by omega⟩

/-! ## Corollary 28 -/

/-- **Corollary 28** (`cor:three-singleton-hard`). -/
theorem three_singleton_hard : Statement.three_singleton_hard := by
  intro k hk 𝒢
  constructor
  · obtain ⟨C, hC⟩ := nearQuadraticUpper (show 2 ≤ k by omega)
    refine ⟨C, fun n hn => ?_⟩
    obtain ⟨q, hq, T, hT⟩ := hC n hn
    exact ⟨q, hq, T, fun G => hT ⟨G.1, trivial⟩⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine nearQuadraticLower_of_family (N := 12 * (17 + 3 * q))
    (n₁ := 12 * (17 + 3 * q) + 2 * q ^ 2) (by positivity) fun n hn => ?_
  -- the numbers of vertices: `p` in the base graph, `R` in each attached clique
  set t := n / (12 * (17 + 3 * q)) with ht
  have ht1 : 1 ≤ t := (Nat.one_le_div_iff (by positivity)).mpr (by omega)
  set p := 3 * t + 3 with hp
  set R := 3 * p + q with hR
  have hpn : (17 + 3 * q) * p + q ^ 2 ≤ n := by
    have h1 : 12 * (17 + 3 * q) * t ≤ n := Nat.mul_div_le n _
    have h2 : (17 + 3 * q) * p ≤ (17 + 3 * q) * (6 * t) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, n = p + M + q * R :=
    ⟨n - (p + q * R), by have : p + q * R ≤ n := by { rw [hR]; nlinarith }; omega⟩
  have hM' : 4 ^ 2 * p ≤ M := by
    rw [hR] at hM
    nlinarith
  obtain ⟨φ⟩ := exists_embedding (t := t) (V := Fin p) (by rw [Fintype.card_fin]; omega)
  obtain ⟨a, b, c, hab, hac, hbc, hC⟩ := card_eq_three.mp (show #(univ.map φ)ᶜ = 3 by
    rw [card_compl, card_map, card_univ, card_triangleVerts, Fintype.card_fin]
    omega)
  have hmem (v : Fin p) (hv : v ∈ ({a, b, c} : Finset (Fin p))) : v ∉ Set.range φ := by
    rw [← hC] at hv
    simpa using hv
  have ha := hmem a (by simp)
  have hb := hmem b (by simp)
  have hc := hmem c (by simp)
  have h4 (z : Pairs t × Pairs t) :=
    gadget_path hM' ht1 hab hac hbc ha hb hc z.1 z.2
  obtain ⟨V, _, _, G, hV, hsim, hG⟩ := exists_family (R := R) (by norm_num)
    (fun z => ⟨(h4 z).1, (h4 z).2.1⟩) q fun z => by
      have h5 := (h4 z).2.2
      split_ifs at h5 <;> omega
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [hV, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hM])
  refine ⟨t, p, M, φ, path a b c, fun z => (G z).map e, fun v => v + 3 ≠ 3 * p + q, le_rfl,
    le_trans (Nat.le_mul_of_pos_left p (by positivity)) hM', by omega, fun i j h => ?_,
    hsim.trans ⟨fun S => {u | e u ∈ S}, fun _ => 0, fun z S => cutSize_map_equiv e _ S⟩,
    fun z => ?_⟩
  · obtain ⟨h | h | h | h, -⟩ := path_adj.mp h
    · exact ha ⟨i, h.1⟩
    · exact hb ⟨i, h.1⟩
    · exact hb ⟨i, h.1⟩
    · exact hc ⟨i, h.1⟩
  · obtain ⟨hconn, hval, P, hP, hs⟩ := hG z
    refine ⟨⟨(connected_map_equiv e).mpr hconn, KPartition.rename e P, ?_, ?_⟩, ?_⟩
    · rw [isMinKCut_iff, cost_rename, minKCut_map_equiv]
      exact (isMinKCut_iff _ _).mp hP
    · rw [singletons_rename, hs]
    · have h5 := (h4 z).2.2
      rw [minKCut_map_equiv, hval]
      split_ifs at h5 with h
      · exact ⟨fun _ => h, fun _ => by omega⟩
      · exact ⟨fun h' => absurd (by omega) h', fun h' => absurd h' h⟩

end ExactKCut
