import ExactKCut.Proofs.LowerBound
import ExactKCut.Proofs.Switching

/-!
# Proposition 22: a quantum lower bound for sparse graphs

Take two copies of a cycle `0, 1, …, p - 1`, and switch the edge `{i, i + 1}` if `z i = 1`. A walk
once around the cycle ends in the copy where it began if the number of switches is even, and in the
other copy if it is odd. So the graph has two components in the first case and is connected in the
second. Add a complete graph on one or two more vertices as a further component. Then `λ₃ = 0` if
the number of switches is even, and `λ₃ > 0` if it is odd. So the value tells the parity of `p`
bits, and this takes `Ω(p)` queries (`quantumNeeds_of_parity`).

The manuscript adds an isolated vertex to a graph for which connectivity is hard, and quotes the
lower bound for connectivity from Dürr, Heiligman, Høyer and Mhalla. Here the reduction starts from
parity instead.
-/

namespace ExactKCut

open Finset Checks QuantumQueryProblems.MinimumCut.Lower
open scoped Classical

/-- If there is a `k`-partition, then `λ_k(G) = 0` exactly when some `k`-partition cuts no edge. -/
theorem minKCut_eq_zero_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    [Nonempty (KPartition V k)] : minKCut G k = 0 ↔
      ∃ P : KPartition V k, ∀ u v, G.Adj u v → P.label u = P.label v := by
  constructor
  · intro h
    obtain ⟨P, -, hP⟩ := exists_isMinKCut (G := G) (k := k)
    refine ⟨P, fun u v huv => ?_⟩
    by_contra hne
    exact notMem_empty _ (card_eq_zero.mp (hP.trans h) ▸ (mem_crossing G).mpr ⟨huv, hne⟩)
  · rintro ⟨P, hP⟩
    refine Nat.eq_zero_of_le_zero ((minKCut_le G P).trans_eq (card_eq_zero.mpr ?_))
    refine eq_empty_of_forall_notMem fun e he => ?_
    induction e with | _ u v
    obtain ⟨huv, hne⟩ := (mem_crossing G).mp he
    exact hne (hP u v huv)

theorem bodd_eq_true_iff {n : ℕ} : n.bodd = true ↔ Odd n := by
  rw [Nat.odd_iff, Nat.mod_two_of_bodd]
  cases n.bodd <;> simp

/-! ## Two copies of a cycle -/

section twist

variable {p : ℕ} [NeZero p] (hp : 3 ≤ p)

/-- The edges `{i, i + 1}` of the cycle `0, 1, …, p - 1`. -/
def cycleEdge : Fin p ↪ Sym2 (Fin p) :=
  ⟨fun i => s(i, i + 1), fun i j h => by
    rcases Sym2.eq_iff.mp h with h | ⟨h1, h2⟩
    · exact h.1
    · have h3 : (1 + 1 : Fin p) = 0 := by
        rw [h1, add_assoc] at h2
        exact add_eq_left.mp h2
      have h4 := congrArg Fin.val h3
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < p by omega),
        Nat.mod_eq_of_lt (show 2 < p by omega)] at h4⟩

/-- Two copies of the cycle, in which the edge `{i, i + 1}` is switched if `z i = 1`. -/
def twist (z : Fin p → Bool) : SimpleGraph (Bool × Fin p) :=
  twoCopies (pairGraph (cycleEdge hp) fun _ => true) (pairGraph (cycleEdge hp) z)

include hp in
theorem fin_ne_add_one (i : Fin p) : i ≠ i + 1 := fun h => by
  have h1 := congrArg Fin.val (left_eq_add.mp h)
  simp [Nat.mod_eq_of_lt (show 1 < p by omega)] at h1

/-- The edges are the pairs of `(a, i)` and `(a + z i, i + 1)`. -/
theorem twist_adj_iff {z : Fin p → Bool} {v w : Bool × Fin p} : (twist hp z).Adj v w ↔
    ∃ a i, s(v, w) = s((a, i), (a ^^ z i, i + 1)) := by
  have key (a : Bool) (i : Fin p) : (twist hp z).Adj (a, i) (a ^^ z i, i + 1) := by
    refine ⟨(pairGraph_adj_of_eq _ rfl (fin_ne_add_one hp i)).mpr rfl, ?_⟩
    dsimp only
    rw [pairGraph_adj_of_eq (φ := cycleEdge hp) z rfl (fin_ne_add_one hp i)]
    cases a <;> cases z i <;> simp
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨i, -, hi⟩, hne⟩ := pairGraph_adj.mp h1
    rw [pairGraph_adj_of_eq z hi hne] at h2
    obtain ⟨a, x⟩ := v
    obtain ⟨b, y⟩ := w
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨a, i, ?_⟩
      congr 2
      revert h2
      cases a <;> cases b <;> cases z i <;> simp
    · refine ⟨b, i, Sym2.eq_swap.trans ?_⟩
      congr 2
      revert h2
      cases a <;> cases b <;> cases z i <;> simp
  · rintro ⟨a, i, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key a i
    · exact (key a i).symm

theorem fin_ofNat_succ (m : ℕ) : Fin.ofNat p (m + 1) = Fin.ofNat p m + 1 := by
  ext
  simp [Fin.val_add, Nat.add_mod]

theorem fin_ofNat_val (i : Fin p) : Fin.ofNat p i = i := Fin.ext (Nat.mod_eq_of_lt i.2)

/-- The number of switched edges among the first `m` steps from `0` around the cycle. -/
def switches (z : Fin p → Bool) (m : ℕ) : ℕ := ∑ j ∈ range m, (z (Fin.ofNat p j)).toNat

theorem switches_self (z : Fin p → Bool) : switches z p = hw z := by
  rw [switches, sum_range, hw, ones, card_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [fin_ofNat_val]
  cases z i <;> simp

theorem switches_succ (z : Fin p → Bool) (m : ℕ) :
    switches z (m + 1) = switches z m + (z (Fin.ofNat p m)).toNat := sum_range_succ _ _

/-- For an even number of switches the graph is not connected: there is a colouring that uses both
colours, and no edge joins vertices of different colours. -/
theorem exists_coloring {z : Fin p → Bool} (h : Even (hw z)) : ∃ c : Bool × Fin p → Bool,
    (∀ a, c (a, 0) = a) ∧ ∀ v w, (twist hp z).Adj v w → c v = c w := by
  refine ⟨fun v => v.1 ^^ (switches z v.2).bodd, fun a => by simp [switches], ?_⟩
  have key (a : Bool) (i : Fin p) :
      (a ^^ (switches z i).bodd) = ((a ^^ z i) ^^ (switches z (i + 1 : Fin p)).bodd) := by
    have h1 : (switches z (i + 1 : Fin p)).bodd = (switches z (i + 1 : ℕ)).bodd := by
      have h2 : ((i + 1 : Fin p) : ℕ) = (i + 1 : ℕ) % p := by
        rw [← congrArg Fin.val (fin_ofNat_val (i + 1)), ← fin_ofNat_val i, ← fin_ofNat_succ]
        simp
      rw [h2]
      rcases (Nat.succ_le_of_lt i.2).lt_or_eq with hi | hi
      · rw [Nat.mod_eq_of_lt hi]
      · rw [show (i : ℕ) + 1 = p from hi, Nat.mod_self, switches_self]
        have h3 : (hw z).bodd = false := by
          rwa [← Bool.not_eq_true, bodd_eq_true_iff, Nat.not_odd_iff_even]
        simp [h3, switches]
    rw [h1, switches_succ, fin_ofNat_val, Nat.bodd_add]
    cases a <;> cases z i <;> cases (switches z i).bodd <;> rfl
  intro v w hvw
  obtain ⟨a, i, h⟩ := (twist_adj_iff hp).mp hvw
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key a i
  · exact (key a i).symm

/-- For an odd number of switches the graph is connected: a function that takes the same value at
the ends of each edge is constant. -/
theorem eq_of_odd {z : Fin p → Bool} (h : Odd (hw z)) {β : Type} {f : Bool × Fin p → β}
    (hf : ∀ v w, (twist hp z).Adj v w → f v = f w) (v w : Bool × Fin p) : f v = f w := by
  -- `m` steps from `(a, 0)`
  have walk (a : Bool) (m : ℕ) :
      f (a, 0) = f (a ^^ (switches z m).bodd, Fin.ofNat p m) := by
    induction m with
    | zero => simp [switches]
    | succ m ih =>
      rw [ih, switches_succ, fin_ofNat_succ, Nat.bodd_add]
      refine (hf _ _ ((twist_adj_iff hp).mpr ⟨_, _, rfl⟩)).trans ?_
      congr 2
      cases a <;> cases z (Fin.ofNat p m) <;> cases (switches z m).bodd <;> rfl
  -- once around the cycle
  have h1 : f (false, 0) = f (true, 0) := by
    have h2 : Fin.ofNat p p = 0 := Fin.ext (by simp)
    simpa [switches_self, bodd_eq_true_iff.mpr h, h2] using walk false p
  have h2 (v : Bool × Fin p) : f v = f (false, 0) := by
    obtain ⟨a, i⟩ := v
    have h3 := walk (a ^^ (switches z i).bodd) i
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, fin_ofNat_val] at h3
    rw [← h3]
    cases a ^^ (switches z i).bodd
    · rfl
    · exact h1.symm
  rw [h2 v, h2 w]

/-! ## One more component -/

variable (r : ℕ)

/-- The hard graph: two copies of a cycle with switched edges, and a complete graph on `r` more
vertices, where `r` is `1` or `2`. -/
def sparse (z : Fin p → Bool) : SimpleGraph ((Bool × Fin p) ⊕ Fin r) :=
  (twist hp z).map Function.Embedding.inl ⊔ (⊤ : SimpleGraph (Fin r)).map Function.Embedding.inr

/-- For `r ≥ 1`, the value `λ₃` is zero, which means that the graph has at least three components,
exactly when the number of switches is even. -/
theorem minKCut_sparse_eq_zero_iff (hr : 1 ≤ r) (z : Fin p → Bool) :
    minKCut (sparse hp r z) 3 = 0 ↔ ¬Odd (hw z) := by
  have : Nonempty (KPartition ((Bool × Fin p) ⊕ Fin r) 3) :=
    (nonempty_kPartition_iff (by norm_num)).mpr (by simp; omega)
  rw [minKCut_eq_zero_iff]
  constructor
  · rintro ⟨P, hP⟩ hodd
    rcases P.exists_split with ⟨v, w, h⟩ | ⟨s, t, h⟩
    · exact h (eq_of_odd hp hodd (f := fun v => P.label (.inl v))
        (fun v w hvw => hP _ _ (by simpa [sparse] using hvw)) v w)
    · exact h (hP _ _ (by simpa [sparse] using fun hst => h (by rw [hst])))
  · intro heven
    obtain ⟨c, hc0, hc⟩ := exists_coloring hp (Nat.not_odd_iff_even.mp heven)
    refine ⟨⟨Sum.elim (fun v => if c v then 1 else 0) fun _ => 2, fun i => ?_⟩, ?_⟩
    · fin_cases i
      · exact ⟨.inl (false, 0), by simp [hc0]⟩
      · exact ⟨.inl (true, 0), by simp [hc0]⟩
      · exact ⟨.inr ⟨0, hr⟩, rfl⟩
    · rintro (v | s) (w | t) h
      · simp [hc v w (by simpa [sparse] using h)]
      · simp [sparse] at h
      · simp [sparse] at h
      · rfl

/-- For `r ≤ 2`, the graph has at most as many edges as vertices. -/
theorem card_edges_sparse_le (hr : r ≤ 2) (z : Fin p → Bool) :
    #(edges (sparse hp r z)) ≤ 2 * p + r := by
  -- one edge for each vertex
  let f : (Bool × Fin p) ⊕ Fin r → Sym2 ((Bool × Fin p) ⊕ Fin r) := Sum.elim
    (fun v => s(.inl v, .inl (v.1 ^^ z v.2, v.2 + 1))) fun s => s(.inr s, .inr s.rev)
  have h : edges (sparse hp r z) ⊆ univ.image f := fun e he => by
    induction e with | _ v w
    rw [mem_edges] at he
    rcases v with v | s <;> rcases w with w | t
    · obtain ⟨a, i, h⟩ := (twist_adj_iff hp).mp (show (twist hp z).Adj v w by
        simpa [sparse] using he)
      refine mem_image.mpr ⟨.inl (a, i), mem_univ _, ?_⟩
      exact (congrArg (Sym2.map Sum.inl) h).symm
    · simp [sparse] at he
    · simp [sparse] at he
    · refine mem_image.mpr ⟨.inr s, mem_univ _, ?_⟩
      have hst : s ≠ t := by simpa [sparse] using he
      have : s.rev = t := by
        rw [Fin.ext_iff, Fin.val_rev]
        omega
      rw [← this]
      rfl
  refine (card_le_card h).trans (card_image_le.trans ?_)
  simp

end twist

theorem card_edges_map {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (φ : U ↪ V) (G : SimpleGraph U) : #(edges (G.map φ)) = #(edges G) := by
  rw [← card_map φ.sym2Map]
  congr 1
  ext e
  simp [edges, SimpleGraph.edgeSet_map]

/-- **Proposition 22** (`prop:quantum-lb`). -/
theorem quantum_lb : Statement.quantum_lb := by
  refine ⟨1 / 100, by norm_num, 7, fun n hn => ?_⟩
  obtain ⟨p, r, rfl, hp, hr1, hr2⟩ : ∃ p r, n = 2 * p + r ∧ 3 ≤ p ∧ 1 ≤ r ∧ r ≤ 2 :=
    ⟨(n - 1) / 2, n - 2 * ((n - 1) / 2), by omega, by omega, by omega, by omega⟩
  have : NeZero p := ⟨by omega⟩
  let e : (Bool × Fin p) ⊕ Fin r ≃ Fin (2 * p + r) := Fintype.equivFinOfCardEq (by simp)
  have hG : OneBitArrays (sparse hp r) := (oneBitArrays_twoCopies _ (cycleEdge hp)).sup (by simp)
  obtain ⟨d, I, hI, hloc⟩ := hG.exists_inputs e
  refine ⟨d, ?_, fun q hq => ?_⟩
  · have h1 := sum_deg (I fun _ => false).graph
    rw [deg_graph, hI] at h1
    have h2 : #(edges ((sparse hp r fun _ => false).map e)) = _ := card_edges_map e.toEmbedding _
    have h3 := card_edges_sparse_le hp r hr2 fun _ => false
    omega
  · have h1 := quantumNeeds_of_parity (𝒳 := Set.univ)
      (Good := fun (I : ArrayInput (2 * p + r) d) (v : ℕ) => v = minKCut I.graph 3) I hloc
      (fun v => decide (v ≠ 0)) (fun z => ⟨trivial, fun v hv => by
        rw [decide_eq_true_iff, hv, hI, minKCut_map_equiv, ne_eq,
          minKCut_sparse_eq_zero_iff hp r hr1, not_not]⟩) q hq
    rw [Fintype.card_fin] at h1
    refine le_trans ?_ h1
    have h2 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have h3 : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
    push_cast
    linarith

end ExactKCut
