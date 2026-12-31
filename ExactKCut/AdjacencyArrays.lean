import ExactKCut.Basic
import QuantumQueryComplexity.Quantum.Relation

/-!
# The quantum adjacency-array model

An input is a simple graph on `Fin n` together with, for every vertex `v`, an arbitrary ordering
`f_v` of its neighbours. A query `(v, i)` with `i < d v` returns `f_v(i)`.

*Supplied degrees.* The degree sequence `d` is part of the type `ArrayInput n d`, so an algorithm
is chosen knowing `d`, and the queries are exactly the `∑ v, d v = 2m` positions of the arrays.

*Charged degrees.* The algorithm knows only `n`. A query is a degree probe `v`, answered by the
degree, or a neighbour probe `(v, i)`, answered by `f_v(i)`, or by `none` if `v` has at most `i`
neighbours. Degrees are below `n`, so a degree always fits its answer type.

Algorithms are the unitary query algorithms `QAlg` of `QuantumQueryComplexity`, with an arbitrary
finite workspace and one measurement at the end.
-/

namespace ExactKCut

open Finset QuantumQueryComplexity
open scoped Classical

/-- The positions `(v, i)`, `i < d v`, of the adjacency arrays. -/
abbrev Slot {n : ℕ} (d : Fin n → ℕ) := Σ v : Fin n, Fin (d v)

/-- A simple graph with degree sequence `d`, given by adjacency arrays. -/
structure ArrayInput (n : ℕ) (d : Fin n → ℕ) where
  /-- The graph. -/
  graph : SimpleGraph (Fin n)
  /-- `nbr v i` is `f_v(i)`, the `i`-th neighbour of `v`. -/
  nbr : ∀ v, Fin (d v) → Fin n
  /-- No neighbour is listed twice. -/
  nbr_injective : ∀ v, Function.Injective (nbr v)
  /-- Exactly the neighbours are listed. -/
  adj_iff : ∀ v u, graph.Adj v u ↔ ∃ i, nbr v i = u

namespace ArrayInput

variable {n : ℕ} {d : Fin n → ℕ}

/-- The oracle when the degrees are supplied. -/
def read (I : ArrayInput n d) : Slot d → Fin n := fun s => I.nbr s.1 s.2

/-- The oracle when degree probes are charged. -/
def readCharged (I : ArrayInput n d) : Fin n ⊕ Fin n × Fin n → Fin (n + 1) ⊕ Option (Fin n)
  | .inl v => .inl (Fin.ofNat (n + 1) (d v))
  | .inr (v, i) => .inr (if h : i < d v then some (I.nbr v ⟨i, h⟩) else none)

end ArrayInput

/-- Some quantum algorithm with `q` queries gives, on every input of the family `𝒳`, a `Good`
output with probability at least `1 - ε`. The input `x` is accessed through the oracle `read x`. -/
def QuantumSolvable {ι σ X O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (𝒳 : Set X) (read : X → ι → σ) (Good : X → O → Prop) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
    SolvesWithErrorOn A q (fun x : 𝒳 => read x) (fun x => Good x) ε

/-- Every quantum algorithm with error at most `1/3` on the family `𝒳` makes at least `b` queries. -/
def QuantumNeeds {ι σ X O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (𝒳 : Set X) (read : X → ι → σ) (Good : X → O → Prop) (b : ℝ) : Prop :=
  ∀ q : ℕ, QuantumSolvable 𝒳 read Good (1 / 3) q → b ≤ q

end ExactKCut
