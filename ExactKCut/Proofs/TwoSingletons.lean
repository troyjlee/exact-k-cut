import ExactKCut.Proofs.Partitions
import ExactKCut.Proofs.Recovery

/-!
# Lemma 12: the cheapest partition with two singleton parts

Isolating `u` and `v` costs `d(u) + d(v)`, minus one if `u` and `v` are adjacent. So the algorithm
looks for an edge among the pairs of least degree sum.
-/

set_option linter.unusedSectionVars false

namespace ExactKCut

open Finset CutQueryComplexity Checks
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {d : V → ℕ}

/-- Twice the number of edges inside `X`, from the degrees and one cut query. -/
def insideCount (d : V → ℕ) (X : Finset V) : Alg V ℕ := (Prog.ask X).map fun a => ∑ v ∈ X, d v - a

theorem eval_insideCount (hd : deg G = d) (X : Finset V) :
    (insideCount d X).eval (cutSize G) = ∑ v ∈ X, degIn G v X := by
  have h := cutSize_add_sum_degIn G X
  rw [hd] at h
  simp only [insideCount, Prog.eval_map, Prog.eval_ask]
  omega

/-- The number of edges between the disjoint sets `X` and `Y`, from three cut queries. -/
def crossCount (X Y : Finset V) : Alg V ℕ := do
  let a ← Prog.ask X
  let b ← Prog.ask Y
  let c ← Prog.ask (X ∪ Y)
  return (a + b - c) / 2

theorem eval_crossCount (G : SimpleGraph V) {X Y : Finset V} (h : Disjoint X Y) :
    (crossCount X Y).eval (cutSize G) = ∑ w ∈ Y, degIn G w X := by
  have h1 := two_mul_card_between G h
  rw [card_between G h, sum_degIn_comm] at h1
  simp only [crossCount, Prog.bind_eq, Prog.pure_eq, Prog.eval_bind, Prog.eval_ask, Prog.eval_pure]
  omega

/-- Find an edge inside a set `X` of at most `2 ^ j` vertices that contains one: test the two
halves, and if neither contains an edge, search for an edge between them. -/
noncomputable def findInside (d : V → ℕ) : ℕ → Finset V → Alg V (Option (V × V))
  | 0, _ => .pure none
  | j + 1, X => do
    let L := Split.left (2 ^ j) X
    let a ← insideCount d L
    if 0 < a then findInside d j L else
      let b ← insideCount d (X \ L)
      if 0 < b then findInside d j (X \ L) else
        match ← bisect (crossCount L) j (X \ L) with
        | none => return none
        | some y => (bisect (starCount d y) j L).map (Option.map (y, ·))

theorem findInside_spec (hd : deg G = d) {j : ℕ} {X : Finset V} (hX : #X ≤ 2 ^ j)
    (hpos : 0 < ∑ v ∈ X, degIn G v X) :
    ∃ x y, G.Adj x y ∧ x ∈ X ∧ y ∈ X ∧ (findInside d j X).eval (cutSize G) = some (x, y) := by
  induction j generalizing X with
  | zero =>
    obtain ⟨v, hv, hpos⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨w, hw⟩ := card_ne_zero.mp hpos
    obtain ⟨hw, hvw⟩ := mem_filter.mp hw
    exact absurd (card_le_one.mp (by simpa using hX) v hv w hw) hvw.ne
  | succ j ih =>
    have hL := Split.left_subset (2 ^ j) X
    have hLc := Split.card_left_le (2 ^ j) X
    have hR : #(X \ Split.left (2 ^ j) X) ≤ 2 ^ j := Split.card_right_le (by rwa [← pow_succ'])
    simp only [findInside, Prog.bind_eq, Prog.eval_bind, eval_insideCount hd]
    generalize Split.left (2 ^ j) X = L at *
    have hdisj : Disjoint L (X \ L) := disjoint_sdiff
    split_ifs with h1
    · obtain ⟨x, y, hxy, hx, hy, h⟩ := ih hLc h1
      exact ⟨x, y, hxy, hL hx, hL hy, h⟩
    simp only [Prog.eval_bind, eval_insideCount hd]
    split_ifs with h2
    · obtain ⟨x, y, hxy, hx, hy, h⟩ := ih hR h2
      exact ⟨x, y, hxy, sdiff_subset hx, sdiff_subset hy, h⟩
    · have hcross : 0 < ∑ w ∈ X \ L, degIn G w L := by
        rw [← union_sdiff_of_subset hL, sum_union hdisj] at hpos
        simp only [degIn_union G _ hdisj, sum_add_distrib, sum_degIn_comm G L (X \ L)] at hpos
        omega
      obtain ⟨y, hy, hy', hy''⟩ := bisect_spec (count := crossCount L) (read := cutSize G)
        (fun S hS => eval_crossCount G (hdisj.mono_right hS)) hR hcross
      obtain ⟨x, hx, hxy, hx'⟩ := bisect_spec (count := starCount d y) (read := cutSize G)
        (f := fun w => if G.Adj y w then 1 else 0) (j := j) (U := L)
        (fun S _ => by rw [eval_starCount hd, degIn, card_filter]) hLc
        (by rwa [← card_filter])
      refine ⟨y, x, ?_, sdiff_subset hy, hL hx, ?_⟩
      · by_contra hn
        simp only [ite_eq_right hn, lt_irrefl] at hxy
      · rw [Prog.eval_bind, hy'']
        simp only [Prog.eval_map, hx', Option.map_some]

theorem cost_findInside_le (d : V → ℕ) (read : Finset V → ℕ) (j : ℕ) (X : Finset V) :
    (findInside d j X).cost read ≤ 5 * j := by
  induction j generalizing X with
  | zero => simp [findInside]
  | succ j ih =>
    have hin (Y : Finset V) : (insideCount d Y).cost read = 1 := rfl
    simp only [findInside, Prog.bind_eq, Prog.cost_bind, hin]
    generalize Split.left (2 ^ j) X = L
    split_ifs
    · have := ih L
      omega
    simp only [Prog.cost_bind, hin]
    split_ifs
    · have := ih (X \ L)
      omega
    have h1 := cost_bisect_le (count := crossCount L) (read := read) (c := 3) (fun _ => le_rfl) j
      (X \ L)
    rw [Prog.cost_bind]
    rcases (bisect (crossCount L) j (X \ L)).eval read with _ | y
    · simp only [Prog.pure_eq, Prog.cost_pure]
      omega
    · have h2 := cost_bisect_le (fun S => (cost_starCount d y S read).le) j L
      simp only [Prog.cost_map]
      omega

/-- **Lemma 12**, the algorithm: look for an edge between two vertices of degree sum
`d u₀ + d v₀`, where `u₀` has least degree and `v₀` has least degree among the other vertices. -/
noncomputable def leastPair (d : V → ℕ) (u₀ v₀ : V) : Alg V (Option (V × V)) :=
  let B : Finset V := {w | d w = d v₀}
  if d u₀ < d v₀ then (search (starCount d u₀) B).map (Option.map (u₀, ·))
  else do
    let a ← insideCount d B
    if 0 < a then findInside d (Nat.clog 2 (Fintype.card V)) B else return none

theorem cost_leastPair_le (d : V → ℕ) (u₀ v₀ : V) (read : Finset V → ℕ) :
    (leastPair d u₀ v₀).cost read ≤ 7 * (Nat.clog 2 (Fintype.card V) + 1) + 1 := by
  rw [leastPair]
  split_ifs
  · have := cost_search_le (fun S => (cost_starCount d u₀ S read).le) {w | d w = d v₀}
    rw [Prog.cost_map]
    omega
  · have h1 : (insideCount d {w | d w = d v₀}).cost read = 1 := rfl
    simp only [Prog.bind_eq, Prog.cost_bind, h1]
    split_ifs
    · have := cost_findInside_le d read (Nat.clog 2 (Fintype.card V)) {w | d w = d v₀}
      omega
    · simp only [Prog.pure_eq, Prog.cost_pure]
      omega

section leastPair

variable {u₀ v₀ : V} (hu₀ : ∀ w, d u₀ ≤ d w) (hv₀ : ∀ w ≠ u₀, d v₀ ≤ d w)

include hu₀ hv₀

theorem le_deg_add_deg {x y : V} (hxy : x ≠ y) : d u₀ + d v₀ ≤ d x + d y := by
  by_cases hx : x = u₀
  · subst hx
    exact Nat.add_le_add_left (hv₀ y hxy.symm) _
  · have := hv₀ x hx
    have := hu₀ y
    omega

theorem leastPair_spec (hd : deg G = d) :
    (∃ x y, G.Adj x y ∧ d x + d y = d u₀ + d v₀ ∧
      (leastPair d u₀ v₀).eval (cutSize G) = some (x, y)) ∨
    (∀ x y, G.Adj x y → d x + d y ≠ d u₀ + d v₀) ∧
      (leastPair d u₀ v₀).eval (cutSize G) = none := by
  rw [leastPair]
  split_ifs with h
  · -- `u₀` is the only vertex of least degree
    obtain ⟨w, hw, hadj, hs⟩ | ⟨hno, hs⟩ := search_spec (count := starCount d u₀)
      (read := cutSize G) (f := fun w => if G.Adj u₀ w then 1 else 0) (U := {w | d w = d v₀})
      (fun S _ => by rw [eval_starCount hd, degIn, card_filter])
    · refine .inl ⟨u₀, w, ?_, ?_, by rw [Prog.eval_map, hs, Option.map_some]⟩
      · by_contra hn
        simp only [ite_eq_right hn, lt_irrefl] at hadj
      · rw [(mem_filter.mp hw).2]
    · refine .inr ⟨fun x y hxy hsum => ?_, by rw [Prog.eval_map, hs, Option.map_none]⟩
      have key (y : V) (hy : G.Adj u₀ y) (hsum : d u₀ + d y = d u₀ + d v₀) : False := by
        have := hno y (mem_filter.mpr ⟨mem_univ y, by omega⟩)
        simp only [ite_eq_left hy, one_ne_zero] at this
      by_cases hx : x = u₀
      · subst hx
        exact key y hxy hsum
      by_cases hy : y = u₀
      · subst hy
        exact key x hxy.symm (by omega)
      have := hv₀ x hx
      have := hv₀ y hy
      omega
  · -- all pairs of least degree sum lie in `{w | d w = d v₀}`
    simp only [Prog.bind_eq, Prog.eval_bind, eval_insideCount hd]
    split_ifs with hpos
    · obtain ⟨x, y, hxy, hx, hy, hs⟩ := findInside_spec hd
        ((card_le_univ _).trans (Nat.le_pow_clog one_lt_two _)) hpos
      refine .inl ⟨x, y, hxy, ?_, hs⟩
      have := hu₀ v₀
      rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2]
      omega
    · refine .inr ⟨fun x y hxy hsum => hpos ?_, rfl⟩
      have h1 := hu₀ x
      have h2 := hu₀ y
      have h3 := hu₀ v₀
      refine sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨x, mem_filter.mpr ⟨mem_univ x, by omega⟩, card_pos.mpr ⟨y, ?_⟩⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ y, by omega⟩, hxy⟩

end leastPair

theorem card_inter_sym2_pair (G : SimpleGraph V) (x y : V) :
    #(edges G ∩ ({x, y} : Finset V).sym2) = if G.Adj x y then 1 else 0 := by
  split_ifs with h
  · refine le_antisymm (card_inter_sym2_le_one G card_le_two) (card_pos.mpr ⟨s(x, y), ?_⟩)
    simp [h]
  · refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun e he => ?_)
    induction e with | _ a b
    simp only [mem_inter, mem_edges, mk_mem_sym2_iff, mem_insert, mem_singleton] at he
    obtain ⟨hab, rfl | rfl, rfl | rfl⟩ := he
    exacts [hab.ne rfl, h hab, h hab.symm, hab.ne rfl]

/-- Isolating two vertices `x` and `y`, out of at least three, costs `d(x) + d(y)`, minus one if
they are adjacent. -/
theorem exists_isolate_pair (hn : 3 ≤ Fintype.card V) {x y : V} (hxy : x ≠ y) :
    ∃ P : KPartition V 3, 2 ≤ #P.singletons ∧ ∀ G : SimpleGraph V,
      cost G P + (if G.Adj x y then 1 else 0) = deg G x + deg G y := by
  have hS : #{x, y} = 2 := card_pair hxy
  have hne : ({x, y} : Finset V)ᶜ.Nonempty := by
    rw [← card_pos, card_compl, hS]
    omega
  refine ⟨isolate {x, y} hS hne, ?_, fun G => ?_⟩
  · rw [← card_isolated]
    exact hS.ge.trans (card_le_card (subset_isolated_isolate hS hne))
  · rw [cost_isolate, ← card_inter_sym2_pair, ← sum_deg_eq, sum_pair hxy]

/-- If `Q` has at least two singleton parts, then for some two vertices `x` and `y` isolating them
costs at most as much as `Q`. -/
theorem exists_deg_add_deg_le {Q : KPartition V k} (hQ : 2 ≤ #Q.singletons) :
    ∃ x y, x ≠ y ∧ deg G x + deg G y ≤ cost G Q + if G.Adj x y then 1 else 0 := by
  rw [← card_isolated] at hQ
  obtain ⟨S, hS, hS₂⟩ := exists_subset_card_eq hQ
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS₂
  refine ⟨x, y, hxy, ?_⟩
  rw [← sum_pair (f := deg G) hxy, sum_deg_eq, card_inter_sym2_pair]
  exact Nat.add_le_add_right (card_le_cost_of_subset_isolated G hS) _

/-- The last step of Lemma 12, for at least three vertices. Let `u₀` have least degree, and let `v₀`
have least degree among the other vertices. For a graph with the degrees `d`, an edge `xy` with
`d x + d y = d u₀ + d v₀`, or the information that there is no such edge, determines a cheapest
partition with at least two singleton parts, and its cost. -/
theorem exists_best_of_search (hn : 3 ≤ Fintype.card V) (d : V → ℕ) :
    ∃ (u₀ v₀ : V) (out : Option (V × V) → KPartition V 3 × ℕ),
      v₀ ≠ u₀ ∧ (∀ w, d u₀ ≤ d w) ∧ (∀ w ≠ u₀, d v₀ ≤ d w) ∧
      ∀ (G : SimpleGraph V) o, deg G = d →
        (∃ x y, G.Adj x y ∧ d x + d y = d u₀ + d v₀ ∧ o = some (x, y)) ∨
          (∀ x y, G.Adj x y → d x + d y ≠ d u₀ + d v₀) ∧ o = none →
        IsBestTwoSingleton G (out o).1 ∧ (out o).2 = cost G (out o).1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (KPartition V 3) := (nonempty_kPartition_iff (by norm_num)).mpr hn
  choose! P hP₂ hP using fun x y : V => exists_isolate_pair hn (x := x) (y := y)
  obtain ⟨u₀, hu₀⟩ := Finite.exists_min d
  obtain ⟨v₀, hv₀, hv₀'⟩ := exists_min_image (univ.erase u₀) d (by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]
    omega)
  replace hv₀' (w) (hw : w ≠ u₀) : d v₀ ≤ d w := hv₀' w (mem_erase.mpr ⟨hw, mem_univ w⟩)
  refine ⟨u₀, v₀, fun
    | none => (P u₀ v₀, d u₀ + d v₀)
    | some (x, y) => (P x y, d x + d y - 1), ne_of_mem_erase hv₀, hu₀, hv₀', fun G o hd ho => ?_⟩
  obtain ⟨x, y, hxy, hsum, rfl⟩ | ⟨hno, rfl⟩ := ho
  · have h1 := hP x y hxy.ne G
    rw [ite_eq_left hxy, hd] at h1
    refine ⟨⟨hP₂ x y hxy.ne, fun Q hQ => ?_⟩, by dsimp only; omega⟩
    obtain ⟨x', y', hxy', h2⟩ := exists_deg_add_deg_le (G := G) hQ
    have h3 := le_deg_add_deg hu₀ hv₀' hxy'
    rw [hd] at h2
    dsimp only
    split_ifs at h2 <;> omega
  · have h1 := hP u₀ v₀ (ne_of_mem_erase hv₀).symm G
    rw [ite_eq_right fun h => hno u₀ v₀ h rfl, hd] at h1
    refine ⟨⟨hP₂ u₀ v₀ (ne_of_mem_erase hv₀).symm, fun Q hQ => ?_⟩, by dsimp only; omega⟩
    obtain ⟨x', y', hxy', h2⟩ := exists_deg_add_deg_le (G := G) hQ
    have h3 := le_deg_add_deg hu₀ hv₀' hxy'
    rw [hd] at h2
    dsimp only
    split_ifs at h2 with h4
    · have := hno x' y' h4
      omega
    · omega

/-- **Lemma 12** (`lem:two-singletons`). -/
theorem two_singletons : Statement.two_singletons := by
  intro n hn d
  obtain ⟨u₀, v₀, out, -, hu₀, hv₀, hout⟩ := exists_best_of_search (by simpa) d
  refine detSolvable_of_program ((leastPair d u₀ v₀).map out) fun G hd => ⟨?_, ?_⟩
  · simpa using cost_leastPair_le d u₀ v₀ (cutSize G)
  · rw [Prog.eval_map]
    exact hout G _ hd (leastPair_spec hu₀ hv₀ hd)

end ExactKCut
