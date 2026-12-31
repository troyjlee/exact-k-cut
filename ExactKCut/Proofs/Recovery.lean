import ExactKCut.Proofs.Preliminaries
import ExactKCut.Proofs.Programs
import CutQueryComplexity.Primitive.BinarySearch

/-!
# Lemma 8: recovering the edges in a known pair set

If the degree of `v` is known, two cut queries count the neighbours of `v` in a set. Binary search
with such counts finds one neighbour, or all of them. For a pair set `Q`, each pair is oriented from
its smaller vertex, so that every edge in `Q` is found from one side only.
-/

set_option linter.unusedSectionVars false

namespace ExactKCut

open Finset CutQueryComplexity Checks
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of neighbours of `v` in `T`, from the degree of `v` and two cut queries. -/
def starCount (d : V → ℕ) (v : V) (T : Finset V) : Alg V ℕ := do
  let a ← Prog.ask (T.erase v)
  let b ← Prog.ask (insert v T)
  return (d v + a - b) / 2

theorem eval_starCount {G : SimpleGraph V} {d : V → ℕ} (hd : deg G = d) (v : V) (T : Finset V) :
    (starCount d v T).eval (cutSize G) = degIn G v T := by
  have hdisj : Disjoint {v} (T.erase v) := disjoint_singleton_left.mpr (notMem_erase v T)
  have h1 := two_mul_card_between G hdisj
  have h2 : ({v} ∪ T.erase v : Finset V) = insert v T := by
    ext w
    simp only [mem_union, mem_singleton, mem_erase, mem_insert]
    tauto
  rw [card_between G hdisj, sum_singleton, degIn_erase, h2] at h1
  have h3 : cutSize G {v} = d v := congrFun hd v
  simp only [starCount, Prog.bind_eq, Prog.pure_eq, Prog.eval_bind, Prog.eval_ask, Prog.eval_pure]
  omega

@[simp] theorem cost_starCount (d : V → ℕ) (v : V) (T : Finset V) (read : Finset V → ℕ) :
    (starCount d v T).cost read = 2 := rfl

/-! ## Binary search

`count S` is a program that returns the total weight `∑ w ∈ S, f w` of a set `S`, at least for the
subsets `S` of the set `U` that is searched. -/

section search

variable (count : Finset V → Alg V ℕ)

/-- Find an element of positive weight in a set `U` of at most `2 ^ j` elements that has one. -/
noncomputable def bisect : ℕ → Finset V → Alg V (Option V)
  | 0, U => .pure U.toList.head?
  | j + 1, U => do
    let L := Split.left (2 ^ j) U
    let a ← count L
    if 0 < a then bisect j L else bisect j (U \ L)

/-- Find an element of positive weight in `U`, or report that there is none. -/
noncomputable def search (U : Finset V) : Alg V (Option V) := do
  let m ← count U
  if 0 < m then bisect count (Nat.clog 2 #U) U else return none

/-- Find all elements of positive weight in a set `U` of at most `2 ^ j` elements and total weight
`m`. Only sets of positive weight are divided further. -/
noncomputable def collect : ℕ → Finset V → ℕ → Alg V (Finset V)
  | 0, U, m => .pure (if m = 0 then ∅ else U)
  | j + 1, U, m => do
    let L := Split.left (2 ^ j) U
    if m = 0 then return ∅ else
      let a ← count L
      let A ← collect j L a
      let B ← collect j (U \ L) (m - a)
      return A ∪ B

variable {count} {f : V → ℕ} {read : Finset V → ℕ} {c : ℕ}

theorem bisect_spec {j : ℕ} {U : Finset V} (hf : ∀ S ⊆ U, (count S).eval read = ∑ w ∈ S, f w)
    (hU : #U ≤ 2 ^ j) (hpos : 0 < ∑ w ∈ U, f w) :
    ∃ w ∈ U, 0 < f w ∧ (bisect count j U).eval read = some w := by
  induction j generalizing U with
  | zero =>
    obtain ⟨w, hw, hfw⟩ := (sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hpos
    obtain rfl : U = {w} := eq_singleton_iff_unique_mem.mpr
      ⟨hw, fun u hu => card_le_one.mp (by simpa using hU) u hu w hw⟩
    exact ⟨w, hw, hfw, by simp [bisect]⟩
  | succ j ih =>
    have hL := Split.left_subset (2 ^ j) U
    have hR : #(U \ Split.left (2 ^ j) U) ≤ 2 ^ j := Split.card_right_le (by rwa [← pow_succ'])
    have hsum := sum_sdiff hL (f := f)
    simp only [bisect, Prog.bind_eq, Prog.eval_bind, hf _ hL]
    split_ifs with h
    · obtain ⟨w, hw, hw'⟩ := ih (fun S hS => hf S (hS.trans hL)) (Split.card_left_le _ _) h
      exact ⟨w, hL hw, hw'⟩
    · obtain ⟨w, hw, hw'⟩ := ih (fun S hS => hf S (hS.trans sdiff_subset)) hR (by omega)
      exact ⟨w, sdiff_subset hw, hw'⟩

theorem cost_bisect_le (hc : ∀ S, (count S).cost read ≤ c) (j : ℕ) (U : Finset V) :
    (bisect count j U).cost read ≤ c * j := by
  induction j generalizing U with
  | zero => simp [bisect]
  | succ j ih =>
    simp only [bisect, Prog.bind_eq, Prog.cost_bind, Nat.mul_succ]
    have := hc (Split.left (2 ^ j) U)
    split_ifs
    · have := ih (Split.left (2 ^ j) U)
      omega
    · have := ih (U \ Split.left (2 ^ j) U)
      omega

theorem search_spec {U : Finset V} (hf : ∀ S ⊆ U, (count S).eval read = ∑ w ∈ S, f w) :
    (∃ w ∈ U, 0 < f w ∧ (search count U).eval read = some w) ∨
      (∀ w ∈ U, f w = 0) ∧ (search count U).eval read = none := by
  simp only [search, Prog.bind_eq, Prog.eval_bind, hf U Subset.rfl]
  split_ifs with h
  · exact .inl (bisect_spec hf (Nat.le_pow_clog one_lt_two _) h)
  · exact .inr ⟨by simpa using h, rfl⟩

theorem cost_search_le (hc : ∀ S, (count S).cost read ≤ c) (U : Finset V) :
    (search count U).cost read ≤ c * (Nat.clog 2 (Fintype.card V) + 1) := by
  have h1 := hc U
  have h2 := cost_bisect_le hc (Nat.clog 2 #U) U
  have h3 : c * Nat.clog 2 #U ≤ c * Nat.clog 2 (Fintype.card V) :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (card_le_univ U))
  simp only [search, Prog.bind_eq, Prog.cost_bind, Nat.mul_succ]
  split_ifs
  · omega
  · simp only [Prog.pure_eq, Prog.cost_pure]
    omega

theorem collect_spec (hc : ∀ S, (count S).cost read ≤ c) {j : ℕ} {U : Finset V}
    (hf : ∀ S ⊆ U, (count S).eval read = ∑ w ∈ S, f w) (hU : #U ≤ 2 ^ j) :
    (collect count j U (∑ w ∈ U, f w)).eval read = {w ∈ U | 0 < f w} ∧
      (collect count j U (∑ w ∈ U, f w)).cost read ≤ c * j * ∑ w ∈ U, f w := by
  induction j generalizing U with
  | zero =>
    refine ⟨?_, by simp [collect]⟩
    simp only [collect, Prog.eval_pure]
    split_ifs with h
    · rw [sum_eq_zero_iff] at h
      exact (filter_false_of_mem fun w hw => by simp [h w hw]).symm
    · obtain ⟨w, hw, hfw⟩ := exists_ne_zero_of_sum_ne_zero h
      refine (filter_true_of_mem fun u hu => ?_).symm
      rw [card_le_one.mp (by simpa using hU) u hu w hw]
      exact Nat.pos_of_ne_zero hfw
  | succ j ih =>
    have hL := Split.left_subset (2 ^ j) U
    have hR : #(U \ Split.left (2 ^ j) U) ≤ 2 ^ j := Split.card_right_le (by rwa [← pow_succ'])
    have hsum := sum_sdiff hL (f := f)
    obtain ⟨hL1, hL2⟩ := ih (fun S hS => hf S (hS.trans hL)) (Split.card_left_le _ _)
    obtain ⟨hR1, hR2⟩ := ih (fun S hS => hf S (hS.trans sdiff_subset)) hR
    simp only [collect]
    split_ifs with h
    · rw [sum_eq_zero_iff] at h
      exact ⟨(filter_false_of_mem fun w hw => by simp [h w hw]).symm, by simp⟩
    · have hsub : ∑ w ∈ U, f w - ∑ w ∈ Split.left (2 ^ j) U, f w =
          ∑ w ∈ U \ Split.left (2 ^ j) U, f w := by omega
      simp only [Prog.bind_eq, Prog.pure_eq, Prog.eval_bind, Prog.cost_bind, Prog.eval_pure,
        Prog.cost_pure, hf _ hL, hsub, hL1, hR1]
      refine ⟨by rw [← filter_union, union_sdiff_of_subset hL], ?_⟩
      have h1 := hc (Split.left (2 ^ j) U)
      have h2 : c ≤ c * ∑ w ∈ U, f w := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
      rw [← hsum] at h2 ⊢
      calc _ ≤ c + (c * j * ∑ w ∈ Split.left (2 ^ j) U, f w +
            (c * j * ∑ w ∈ U \ Split.left (2 ^ j) U, f w + 0)) := by gcongr
        _ ≤ c * (∑ w ∈ U \ Split.left (2 ^ j) U, f w + ∑ w ∈ Split.left (2 ^ j) U, f w) +
            c * j * (∑ w ∈ U \ Split.left (2 ^ j) U, f w + ∑ w ∈ Split.left (2 ^ j) U, f w) := by
          rw [mul_add (c * j)]
          omega
        _ = _ := by ring

end search

/-! ## Pair sets -/

variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}

/-- The larger endpoints of the pairs in `Q` whose smaller endpoint is `v`. -/
def targets (Q : Finset (Sym2 (Fin n))) (v : Fin n) : Finset (Fin n) := {w | v < w ∧ s(v, w) ∈ Q}

/-- The edges in `Q`, listed by their smaller endpoints. -/
theorem edges_inter_eq (G : SimpleGraph (Fin n)) (Q : Finset (Sym2 (Fin n))) :
    edges G ∩ Q = univ.biUnion fun v => {w ∈ targets Q v | G.Adj v w}.image fun w => s(v, w) := by
  ext e
  simp only [mem_inter, mem_biUnion, mem_univ, true_and, mem_image, mem_filter, targets]
  constructor
  · induction e with | _ a b
    rintro ⟨hab, hQ⟩
    rw [mem_edges] at hab
    rcases lt_or_gt_of_ne hab.ne with h | h
    · exact ⟨a, b, ⟨⟨h, hQ⟩, hab⟩, rfl⟩
    · exact ⟨b, a, ⟨⟨h, Sym2.eq_swap ▸ hQ⟩, hab.symm⟩, Sym2.eq_swap⟩
  · rintro ⟨v, w, ⟨⟨-, hQ⟩, hvw⟩, rfl⟩
    exact ⟨mem_edges.mpr hvw, hQ⟩

theorem sum_degIn_targets (G : SimpleGraph (Fin n)) (Q : Finset (Sym2 (Fin n))) :
    ∑ v, degIn G v (targets Q v) = #(edges G ∩ Q) := by
  rw [edges_inter_eq, card_biUnion]
  · exact sum_congr rfl fun v _ => (card_image_of_injective _ fun _ _ => Sym2.congr_right.mp).symm
  · intro v _ v' _ hne
    refine disjoint_left.mpr fun e he he' => hne ?_
    simp only [mem_image, mem_filter, targets, mem_univ, true_and] at he he'
    obtain ⟨w, ⟨⟨h1, -⟩, -⟩, rfl⟩ := he
    obtain ⟨w', ⟨⟨h2, -⟩, -⟩, h⟩ := he'
    rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨rfl, rfl⟩
    · exact h.symm
    · exact absurd h1 h2.not_gt

/-- **Lemma 8**, the algorithm: recover all edges in `Q`, for a graph with degrees `d`. -/
noncomputable def recover (d : Fin n → ℕ) (Q : Finset (Sym2 (Fin n))) :
    Alg (Fin n) (Finset (Sym2 (Fin n))) := do
  let N ← tabulate fun v => do
    let m ← starCount d v (targets Q v)
    collect (starCount d v) (Nat.clog 2 n) (targets Q v) m
  return univ.biUnion fun v => (N v).image fun w => s(v, w)

theorem recover_spec (hd : deg G = d) (Q : Finset (Sym2 (Fin n))) :
    (recover d Q).eval (cutSize G) = edges G ∩ Q ∧
      (recover d Q).cost (cutSize G) ≤ 2 * n + 2 * Nat.clog 2 n * #(edges G ∩ Q) := by
  have key (v : Fin n) := collect_spec (count := starCount d v) (read := cutSize G) (c := 2)
    (f := fun w => if G.Adj v w then 1 else 0) (j := Nat.clog 2 n) (U := targets Q v)
    (fun S => (cost_starCount d v S _).le)
    (fun S _ => by rw [eval_starCount hd, degIn, card_filter])
    ((card_le_univ _).trans (by simpa using Nat.le_pow_clog one_lt_two n))
  have hsum (v : Fin n) : ∑ w ∈ targets Q v, (if G.Adj v w then 1 else 0) =
      degIn G v (targets Q v) := by rw [degIn, card_filter]
  simp only [hsum] at key
  constructor
  · simp only [recover, Prog.bind_eq, Prog.pure_eq, Prog.eval_bind, Prog.eval_pure, eval_tabulate,
      eval_starCount hd, (key _).1, edges_inter_eq]
    congr! 4
    split_ifs <;> simp [*]
  · simp only [recover, Prog.bind_eq, Prog.pure_eq, Prog.cost_bind, Prog.cost_pure, cost_tabulate,
      eval_starCount hd, cost_starCount, add_zero]
    refine (sum_le_sum fun v _ => Nat.add_le_add_left (key v).2 2).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_degIn_targets]
    simp [mul_comm]

/-- A bound on the cost of recovering at most `m` edges. -/
def recoveryCost (n m : ℕ) : ℕ := 2 * n + 2 * Nat.clog 2 n * m

/-- One step of a program: recover the edges in `Q`, if there are at most `m`. -/
theorem recover_step {P : Type} (hd : deg G = d) {Q : Finset (Sym2 (Fin n))} {m b : ℕ}
    (hm : #(edges G ∩ Q) ≤ m) {f : Finset (Sym2 (Fin n)) → Alg (Fin n) P} {Good : P → Prop}
    (hf : (f (edges G ∩ Q)).cost (cutSize G) ≤ b ∧ Good ((f (edges G ∩ Q)).eval (cutSize G))) :
    ((recover d Q).bind f).cost (cutSize G) ≤ recoveryCost n m + b ∧
      Good (((recover d Q).bind f).eval (cutSize G)) := by
  obtain ⟨h1, h2⟩ := recover_spec hd Q
  exact bind_spec h1 (h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _)) hf

/-- Find an edge in `Q`, or report that there is none, for a graph with degrees `d`. -/
noncomputable def findEdge (d : Fin n → ℕ) (Q : Finset (Sym2 (Fin n))) :
    Alg (Fin n) (Option (Sym2 (Fin n))) := do
  let N ← tabulate fun v => search (starCount d v) (targets Q v)
  return if h : ∃ v w, N v = some w then some s(h.choose, h.choose_spec.choose) else none

theorem findEdge_spec (hd : deg G = d) (Q : Finset (Sym2 (Fin n))) :
    (∃ e ∈ edges G ∩ Q, (findEdge d Q).eval (cutSize G) = some e) ∨
      edges G ∩ Q = ∅ ∧ (findEdge d Q).eval (cutSize G) = none := by
  have key (v : Fin n) := search_spec (count := starCount d v) (read := cutSize G)
    (f := fun w => if G.Adj v w then 1 else 0) (U := targets Q v)
    (fun S _ => by rw [eval_starCount hd, degIn, card_filter])
  simp only [findEdge, Prog.bind_eq, Prog.pure_eq, Prog.eval_bind, Prog.eval_pure, eval_tabulate]
  split_ifs with h
  · refine .inl ⟨_, ?_, rfl⟩
    have hs := h.choose_spec.choose_spec
    generalize h.choose_spec.choose = w at hs ⊢
    generalize h.choose = v at hs ⊢
    obtain ⟨u, hu, huv, hu'⟩ | ⟨-, h'⟩ := key v
    · obtain rfl : u = w := Option.some_injective _ (hu'.symm.trans hs)
      refine mem_inter.mpr ⟨mem_edges.mpr ?_, (mem_filter.mp hu).2.2⟩
      by_contra hn
      simp only [ite_eq_right hn, lt_irrefl] at huv
    · rw [hs] at h'
      cases h'
  · refine .inr ⟨eq_empty_of_forall_notMem fun e he => ?_, rfl⟩
    rw [edges_inter_eq] at he
    obtain ⟨v, -, he⟩ := mem_biUnion.mp he
    obtain ⟨w, hw, -⟩ := mem_image.mp he
    obtain ⟨hw, hvw⟩ := mem_filter.mp hw
    obtain ⟨u, -, -, hu⟩ | ⟨h', -⟩ := key v
    · exact h ⟨v, u, hu⟩
    · simpa [hvw] using h' w hw

theorem cost_findEdge_le (d : Fin n → ℕ) (Q : Finset (Sym2 (Fin n))) (read : Finset (Fin n) → ℕ) :
    (findEdge d Q).cost read ≤ n * (2 * (Nat.clog 2 n + 1)) := by
  simp only [findEdge, Prog.bind_eq, Prog.pure_eq, Prog.cost_bind, Prog.cost_pure, cost_tabulate,
    add_zero]
  refine (sum_le_card_nsmul _ _ _ fun v _ =>
    cost_search_le (fun S => (cost_starCount d v S read).le) _).trans_eq ?_
  simp

/-- **Lemma 8** (`lem:pair-recovery`). -/
theorem pair_recovery : Statement.pair_recovery := by
  refine ⟨6, fun n d Q => ⟨2 * n + 2 * Nat.clog 2 n * #Q, capped (recover d Q) _, fun G hd => ?_⟩⟩
  obtain ⟨h1, h2⟩ := recover_spec hd Q
  have h3 := run_capped (h2.trans (by gcongr; exact inter_subset_right :
    _ ≤ 2 * n + 2 * Nat.clog 2 n * #Q))
  refine ⟨by rw [DTree.eval, h3, h1], ?_⟩
  rw [DTree.cost, h3]
  have h4 : ((recover d Q).cost (cutSize G) : ℝ) ≤
      2 * n + 2 * Nat.clog 2 n * #(edges G ∩ Q) := by exact_mod_cast h2
  refine h4.trans ?_
  rcases (edges G ∩ Q).eq_empty_or_nonempty with h | ⟨e, he⟩
  · simp only [h, card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have hn : 2 ≤ n := by
      induction e with | _ a b
      have := (mem_edges.mp (mem_inter.mp he).1).ne
      omega
    have h5 := mul_le_mul_of_nonneg_right (clog_le_log hn)
      (Nat.cast_nonneg #(edges G ∩ Q) : (0 : ℝ) ≤ _)
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end ExactKCut
