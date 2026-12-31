import ExactKCut.Basic
import CutQueryComplexity.Model.RandomizedComposition

/-!
# The cut-query model

A query is a vertex set `S` and its answer is the number `q_G(S)`. Algorithms are the decision
trees of `CutQueryComplexity`, chosen before the graph: `DTree I A O q` is deterministic and
`RTree I A O q` is randomized. In both, the index `q` bounds the number of queries on every run,
so all bounds are worst-case, as in the paper. Local computation is free.

Only the class of graphs, the output and the error change from statement to statement, so the
statements use the two abbreviations below.
-/

namespace ExactKCut

open CutQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] {O : Type}

/-- Some deterministic algorithm with at most `q` cut queries gives a `Good` output on every graph
of the class `𝒢`. -/
def DetSolvable (𝒢 : SimpleGraph V → Prop) (Good : SimpleGraph V → O → Prop) (q : ℕ) : Prop :=
  ∃ T : DTree (Finset V) ℕ O q,
    T.Solves (fun G : {G // 𝒢 G} => cutSize G.1) fun G => Good G.1

/-- Some randomized algorithm with at most `q` cut queries on every run gives, on every graph of
the class `𝒢`, a `Good` output with probability at least `1 - ε`. -/
def RandSolvable (𝒢 : SimpleGraph V → Prop) (Good : SimpleGraph V → O → Prop) (ε : ℝ) (q : ℕ) :
    Prop :=
  ∃ T : RTree (Finset V) ℕ O q,
    T.SolvesWithError (fun G : {G // 𝒢 G} => cutSize G.1) (fun G => Good G.1) ε

/-- The class of all simple graphs. -/
abbrev AllGraphs : SimpleGraph V → Prop := fun _ => True

end ExactKCut
