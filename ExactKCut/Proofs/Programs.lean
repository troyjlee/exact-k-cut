import ExactKCut.Proofs.Counting
import CutQueryComplexity.Model.Prog
import CutQueryComplexity.Model.RandomizedReduction
import CutQueryComplexity.Probability.Events
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Algorithms as query programs

In the statements an algorithm is a decision tree, and its type carries a bound on the number of
queries of every run. The proofs write an algorithm as a program, whose queries are counted run by
run, and turn it into a tree at the end by stopping it after `q` queries. Here `q` bounds its cost
on the graphs for which it must succeed, so on those graphs it is never stopped early.
-/

set_option linter.unusedSectionVars false

namespace ExactKCut

open Finset CutQueryComplexity Probability
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {O P : Type}

/-- A program that asks cut queries and returns a member of `O`. -/
abbrev Alg (V O : Type) : Type := Prog (Finset V) ℕ O

/-! ## From trees to programs -/

section simulate

variable {I A B : Type}

/-- Run a tree made for another oracle, whose answer to a query is computed from the true answer. -/
def simulate (f : I → A → B) : {q : ℕ} → DTree I B O q → Prog I A O
  | 0, o => .pure o
  | _ + 1, Sum.inl o => .pure o
  | _ + 1, Sum.inr (i, next) => .query i fun a => simulate f (next (f i a))

theorem run_simulate (f : I → A → B) {q : ℕ} (T : DTree I B O q) (read : I → A) :
    (simulate f T).run read = T.run fun i => f i (read i) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rcases T with o | ⟨i, next⟩
    · rfl
    · simp only [simulate, Prog.run_query, ih]
      rfl

theorem eval_simulate (f : I → A → B) {q : ℕ} (T : DTree I B O q) (read : I → A) :
    (simulate f T).eval read = T.eval fun i => f i (read i) :=
  congrArg Prod.fst (run_simulate f T read)

theorem cost_simulate_le (f : I → A → B) {q : ℕ} (T : DTree I B O q) (read : I → A) :
    (simulate f T).cost read ≤ q :=
  (congrArg Prod.snd (run_simulate f T read)).trans_le (T.cost_le _)

end simulate

/-! ## From programs to trees -/

/-- Stop `p` after `q` queries. If it has not finished by then, the output is a fixed one. -/
noncomputable def capped (p : Alg V O) (q : ℕ) : DTree (Finset V) ℕ O q :=
  (p.toDTree q).map fun o => o.getD (p.eval fun _ => 0)

theorem run_capped {p : Alg V O} {q : ℕ} {read : Finset V → ℕ} (h : p.cost read ≤ q) :
    (capped p q).run read = (p.eval read, p.cost read) := by
  rw [capped, DTree.run_map, Prog.toDTree_run read p q h]
  rfl

theorem eval_capped {p : Alg V O} {q : ℕ} {read : Finset V → ℕ} (h : p.cost read ≤ q) :
    (capped p q).eval read = p.eval read :=
  congrArg Prod.fst (run_capped h)

/-- It is enough to give a program that succeeds with at most `q` queries on every graph of the
class. -/
theorem detSolvable_of_program {𝒢 : SimpleGraph V → Prop} {Good : SimpleGraph V → O → Prop} {q : ℕ}
    (p : Alg V O) (h : ∀ G, 𝒢 G → p.cost (cutSize G) ≤ q ∧ Good G (p.eval (cutSize G))) :
    DetSolvable 𝒢 Good q := by
  refine ⟨capped p q, fun G => ?_⟩
  rw [eval_capped (h G.1 G.2).1]
  exact (h G.1 G.2).2

theorem DetSolvable.exists_program {𝒢 : SimpleGraph V → Prop} {Good : SimpleGraph V → O → Prop}
    {q : ℕ} (h : DetSolvable 𝒢 Good q) :
    ∃ p : Alg V O, ∀ G, 𝒢 G → p.cost (cutSize G) ≤ q ∧ Good G (p.eval (cutSize G)) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨simulate (fun _ a => a) T, fun G hG => ⟨cost_simulate_le _ T _, ?_⟩⟩
  rw [eval_simulate]
  exact hT ⟨G, hG⟩

/-- Run a randomized algorithm, and then a program that depends on its output. If after every good
output the program succeeds with at most `q'` queries, then the combination has the error of the
first algorithm. -/
theorem RandSolvable.andThen {𝒢 𝒢' : SimpleGraph V → Prop} {Good : SimpleGraph V → O → Prop}
    {Good' : SimpleGraph V → P → Prop} {ε : ℝ} {q q' : ℕ} (h : RandSolvable 𝒢 Good ε q)
    (h𝒢 : ∀ G, 𝒢' G → 𝒢 G) (p : O → Alg V P)
    (hp : ∀ G, 𝒢' G → ∀ o, Good G o →
      (p o).cost (cutSize G) ≤ q' ∧ Good' G ((p o).eval (cutSize G))) :
    RandSolvable 𝒢' Good' ε (q + q') := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T.bind fun o => .ofDeterministic (capped (p o) q'), fun G => ?_⟩
  refine (hT ⟨G.1, h𝒢 G.1 G.2⟩).trans ?_
  rw [RTree.successProb_eq, RTree.successProb_eq, RTree.eval_bind]
  simp only [RTree.eval_ofDeterministic]
  refine ENNReal.toReal_mono (mass_ne_top _ (Good' G.1)) ?_
  change _ ≤ mass (PMF.map (fun o => (capped (p o) q').eval (cutSize G.1)) _) (Good' G.1)
  rw [mass_map]
  refine mass_mono _ fun o ho => ?_
  obtain ⟨h1, h2⟩ := hp G.1 G.2 o ho
  rwa [eval_capped h1]

/-- One step of a program, when the output `o` of its first part and a bound on the cost of that
part are known. -/
theorem bind_spec {p : Alg V O} {f : O → Alg V P} {read : Finset V → ℕ} {o : O} {a b : ℕ}
    {Good : P → Prop} (ho : p.eval read = o) (ha : p.cost read ≤ a)
    (hf : (f o).cost read ≤ b ∧ Good ((f o).eval read)) :
    (p.bind f).cost read ≤ a + b ∧ Good ((p.bind f).eval read) := by
  rw [Prog.cost_bind, Prog.eval_bind, ho]
  exact ⟨Nat.add_le_add ha hf.1, hf.2⟩

/-- A branch of a program: the bounds of both cases are added. -/
theorem ite_spec {c : Prop} [Decidable c] {p₁ p₂ : Alg V P} {read : Finset V → ℕ} {a b : ℕ}
    {Good : P → Prop} (h₁ : c → p₁.cost read ≤ a ∧ Good (p₁.eval read))
    (h₂ : ¬c → p₂.cost read ≤ b ∧ Good (p₂.eval read)) :
    (if c then p₁ else p₂).cost read ≤ a + b ∧ Good ((if c then p₁ else p₂).eval read) := by
  split_ifs with h
  · exact ⟨(h₁ h).1.trans (Nat.le_add_right a b), (h₁ h).2⟩
  · exact ⟨(h₂ h).1.trans (Nat.le_add_left b a), (h₂ h).2⟩

/-! ## Repeating a program -/

section tabulate

variable {β : Type} [DecidableEq β]

/-- Run `f b` for every `b` in the list, and tabulate the outputs. Entries outside the list have a
fixed value. -/
noncomputable def tabulateList (f : β → Alg V O) : List β → Alg V (β → O)
  | [] => .pure fun b => (f b).eval fun _ => 0
  | b :: l => (f b).bind fun o => (tabulateList f l).map fun t => Function.update t b o

theorem eval_tabulateList (f : β → Alg V O) (read : Finset V → ℕ) (l : List β) (b : β)
    (hb : b ∈ l) : (tabulateList f l).eval read b = (f b).eval read := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    simp only [tabulateList, Prog.eval_bind, Prog.eval_map]
    by_cases h : b = c
    · subst h
      exact Function.update_self ..
    · rw [Function.update_of_ne h, ih (List.mem_of_ne_of_mem h hb)]

theorem cost_tabulateList (f : β → Alg V O) (read : Finset V → ℕ) (l : List β) :
    (tabulateList f l).cost read = (l.map fun b => (f b).cost read).sum := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [tabulateList, ih]

variable [Fintype β]

/-- Run `f b` for every `b`, and tabulate the outputs. -/
noncomputable def tabulate (f : β → Alg V O) : Alg V (β → O) := tabulateList f univ.toList

@[simp] theorem eval_tabulate (f : β → Alg V O) (read : Finset V → ℕ) :
    (tabulate f).eval read = fun b => (f b).eval read :=
  funext fun b => eval_tabulateList f read _ b (mem_toList.mpr (mem_univ b))

@[simp] theorem cost_tabulate (f : β → Alg V O) (read : Finset V → ℕ) :
    (tabulate f).cost read = ∑ b, (f b).cost read := by
  rw [tabulate, cost_tabulateList, sum_map_toList]

end tabulate

/-- Query all degrees. -/
noncomputable def degrees : Alg V (V → ℕ) := tabulate fun v => .ask {v}

@[simp] theorem eval_degrees (G : SimpleGraph V) : degrees.eval (cutSize G) = deg G := by
  simp only [degrees, eval_tabulate, Prog.eval_ask]
  rfl

@[simp] theorem cost_degrees (read : Finset V → ℕ) :
    (degrees (V := V)).cost read = Fintype.card V := by
  simp [degrees]

/-! ## Query bounds in terms of `log n` -/

variable {n : ℕ}

/-- `⌈log₂ n⌉ ≤ 3 ln n` for `n ≥ 2`. -/
theorem clog_le_log (hn : 2 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 3 * Real.log n := by
  have h1 : 2 ^ (Nat.clog 2 n - 1) ≤ n := (Nat.pow_pred_clog_lt_self one_lt_two hn).le
  have h2 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have h3 : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two hn
  have h4 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
  have h5 := Real.log_two_gt_d9
  push_cast [Nat.cast_sub h3] at h2
  nlinarith

theorem one_le_log (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

end ExactKCut
