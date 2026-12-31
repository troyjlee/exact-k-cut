import ExactKCut.Checks
import CutQueryComplexity.Reconstruction.CompressedDirected.Endpoint

/-!
# Theorem 3, the upper bound: reconstruction

The paper reconstructs the graph with the additive queries of Grebinski and Kucherov. The library
has a deterministic algorithm that learns every outgoing cut of a directed graph with unit
capacities from `O(n² / log n)` of them. Applied to the directed graph with both arcs of every edge,
it finds the edges.
-/

namespace ExactKCut

open Finset CutQueryComplexity Checks DirectedCertificate
open Reconstruction.CompressedDirected hiding reconstruct reconstruct_run
open scoped Classical

/-- Both arcs of every edge, with capacity one. -/
noncomputable def bothArcs {n : ℕ} (G : SimpleGraph (Fin n)) : WeightedDiGraph (Fin n) where
  c u v := if G.Adj u v then 1 else 0
  nonneg u v := by split_ifs <;> norm_num
  diag v := by simp

/-- For `k ≥ 2`, a deterministic algorithm reconstructs the graph with `O(n² / log n)` queries, and
then finds a minimum `k`-cut without further queries. -/
theorem nearQuadraticUpper {k : ℕ} (hk : 2 ≤ k) : NearQuadraticUpper k fun _ => AllGraphs := by
  refine ⟨4 + 32768 * Real.log 3, fun n hn => ⟨budget (Fin n), ?_, ?_⟩⟩
  · have hn' : (1 : ℝ) < n := by exact_mod_cast hk.trans hn
    have h := budget_bound (V := Fin n) (by simp; omega)
    rw [Fintype.card_fin, mul_div_assoc] at h
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog : 0 < Real.log n := Real.log_pos hn'
    refine h.trans ?_
    gcongr
    linarith
  · choose answer h using fun G : SimpleGraph (Fin n) =>
      exists_isAnswer G (k := k) (by omega) (by simpa using hn)
    refine ⟨((Reconstruction.CompressedDirected.reconstruct (V := Fin n)).mapAnswers
      fun a : ℕ => (a : ℝ)).map fun D => answer D.sym.support, fun G => ?_⟩
    have hout : (fun a : ℕ => (a : ℝ)) ∘ cutSize G.1 = (bothArcs G.1).out := by
      funext S
      rw [Function.comp_apply, cutSize_eq_cut]
      simp [WeightedGraph.cut, WeightedDiGraph.out, bothArcs]
    have hsupp : (honestData (bothArcs G.1)).sym.support = G.1 := by
      ext u v
      by_cases h : G.1.Adj u v <;>
        simp [WeightedGraph.support, honestData, bothArcs, h, G.1.adj_comm v u]
    have hunit : Unit (bothArcs G.1) := fun u v => by
      by_cases h : G.1.Adj u v <;> simp [bothArcs, h]
    rw [DTree.eval_map, DTree.eval, DTree.run_mapAnswers, hout,
      Reconstruction.CompressedDirected.reconstruct_run _ hunit, hsupp]
    exact h G.1

end ExactKCut
