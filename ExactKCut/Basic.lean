import CutQueryComplexity.Problem.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Cuts, `k`-partitions and the minimum `k`-cut

The vocabulary of Section 2 of the paper. Graphs are Mathlib's `SimpleGraph` on a finite vertex
type. A weighted graph (a sparsifier `H`, or the input of Proposition 29) is the
`WeightedGraph` of `CutQueryComplexity`: symmetric, loopless, nonnegative real weights.

A `k`-partition is ordered, as in the paper: it is a tuple `(P₁, …, P_k)` of nonempty parts,
given by the index of the part containing each vertex. There is one exactly when `k ≤ n`
(`Checks.lean`); minima over partitions are `0` by convention when there is none.
-/

namespace ExactKCut

open Finset CutQueryComplexity
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-! ## Cuts of a simple graph -/

/-- The edge set `E`, as a finite set of unordered pairs. -/
def edges (G : SimpleGraph V) : Finset (Sym2 V) := {e | e ∈ G.edgeSet}

/-- `E_G(X, Y)`: the edges with one endpoint in `X` and one in `Y`. -/
def between (G : SimpleGraph V) (X Y : Finset V) : Finset (Sym2 V) :=
  {e ∈ edges G | ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)}

/-- `q_G(S) = |E_G(S, V ∖ S)|`: the answer to the cut query `S`. -/
def cutSize (G : SimpleGraph V) (S : Finset V) : ℕ := #(between G S Sᶜ)

/-- `d_G(v) = q_G({v})`. -/
def deg (G : SimpleGraph V) (v : V) : ℕ := cutSize G {v}

/-- The sorted degree sequence `d₁ ≤ d₂ ≤ ⋯ ≤ dₙ` of a table of degrees: `nthDeg d j` is `d_j`,
counting from `j = 1`. -/
def nthDeg (d : V → ℕ) (j : ℕ) : ℕ := (Multiset.sort (univ.val.map d)).getD (j - 1) 0

/-- The paper's `D = D(G) = d₂`: the second-smallest degree, counted with multiplicity. -/
def secondDeg (G : SimpleGraph V) : ℕ := nthDeg (deg G) 2

/-- The paper's `W = W(G)`: the vertices of degree below `D`. There is at most one. -/
def lowVerts (G : SimpleGraph V) : Finset V := {v | deg G v < secondDeg G}

/-! ## `k`-partitions -/

/-- An ordered partition `(P₁, …, P_k)` of `V` into `k` nonempty parts. -/
@[ext] structure KPartition (V : Type) (k : ℕ) where
  /-- The index of the part containing a vertex. -/
  label : V → Fin k
  /-- No part is empty. -/
  surj : Function.Surjective label

namespace KPartition

instance : Finite (KPartition V k) :=
  Finite.of_injective KPartition.label fun _ _ h => KPartition.ext h

instance : Fintype (KPartition V k) := Fintype.ofFinite _

/-- The part `P_i`. -/
def part (P : KPartition V k) (i : Fin k) : Finset V := {v | P.label v = i}

/-- The indices of the singleton parts. -/
def singletons (P : KPartition V k) : Finset (Fin k) := {i | #(P.part i) = 1}

/-- The indices of the parts with at least two vertices. -/
def large (P : KPartition V k) : Finset (Fin k) := {i | 2 ≤ #(P.part i)}

/-- The vertices that form singleton parts. -/
def isolated (P : KPartition V k) : Finset V := {v | #(P.part (P.label v)) = 1}

/-- The pairs whose endpoints lie in different parts. -/
def separated (P : KPartition V k) : Finset (Sym2 V) := {e | ¬ (e.map P.label).IsDiag}

/-- The pairs whose endpoints lie in different nonsingleton parts. -/
def separatedLarge (P : KPartition V k) : Finset (Sym2 V) :=
  {e ∈ P.separated | ∀ v ∈ e, v ∉ P.isolated}

end KPartition

/-- The edges of `G` crossing `P`. -/
def crossing (G : SimpleGraph V) (P : KPartition V k) : Finset (Sym2 V) := edges G ∩ P.separated

/-- `cost_G(P)`: the number of edges whose endpoints lie in different parts. -/
def cost (G : SimpleGraph V) (P : KPartition V k) : ℕ := #(crossing G P)

/-- `λ_k(G)`, the least cost of a `k`-partition. -/
def minKCut (G : SimpleGraph V) (k : ℕ) : ℕ := ⨅ P : KPartition V k, cost G P

/-- `P` is a minimum `k`-cut of `G`. -/
def IsMinKCut (G : SimpleGraph V) (P : KPartition V k) : Prop :=
  ∀ Q : KPartition V k, cost G P ≤ cost G Q

/-- A complete answer: a minimum `k`-cut together with its value `λ_k(G)`. -/
def IsAnswer (G : SimpleGraph V) (o : KPartition V k × ℕ) : Prop :=
  IsMinKCut G o.1 ∧ o.2 = minKCut G k

/-! ## Weighted graphs -/

/-- `cost_H(P)` for a weighted graph: the total weight between different parts. -/
def wcost (H : WeightedGraph V) (P : KPartition V k) : ℝ :=
  (∑ u, ∑ v, if P.label u = P.label v then 0 else H.w u v) / 2

/-- `λ_k(H)` for a weighted graph. -/
def wMinKCut (H : WeightedGraph V) (k : ℕ) : ℝ := ⨅ P : KPartition V k, wcost H P

/-- **Definition 4.** `H` is a `γ`-cut-sparsifier of `G`: every cut is preserved up to a factor
`1 ± γ`. -/
def IsSparsifier (γ : ℝ) (G : SimpleGraph V) (H : WeightedGraph V) : Prop :=
  ∀ S : Finset V, (1 - γ) * cutSize G S ≤ H.cut S ∧ H.cut S ≤ (1 + γ) * cutSize G S

end

end ExactKCut
