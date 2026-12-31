import ExactKCut.Preliminaries

/-!
# Section 3: exact minimum 3-cut in near-linear queries

Targets: Theorem 1, Lemmas 10–15 and 17. The combinatorial objects (Definitions 1, 2, 3, 5 and
Algorithm 1) are defined for `k`-partitions, because Theorem 18 uses them for every fixed `k`.
-/

namespace ExactKCut

open Finset CutQueryComplexity
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-! ## The constants of Sections 2 and 3 -/

/-- The paper's `α`. -/
def α : ℝ := 1 / 32

/-- The paper's `γ`. -/
def γ : ℝ := 1 / 256

/-- The paper's `τ = (1 + γ) / (1 - γ)`. -/
def τ : ℝ := 257 / 255

/-! ## Atoms, masks and exceptional vertices -/

/-- **Definition 1.** The atom of `x`: the vertices that every partition in `𝒦` puts in the same
part as `x`. -/
def atom (𝒦 : Finset (KPartition V k)) (x : V) : Finset V := {y | ∀ P ∈ 𝒦, P.label y = P.label x}

/-- **Definition 2.** The mask `R(𝒦)`: the pairs that some partition in `𝒦` separates, that is,
the pairs with endpoints in different atoms. The paper's `F(𝒦)` is `edges G ∩ mask 𝒦`. -/
def mask (𝒦 : Finset (KPartition V k)) : Finset (Sym2 V) := {e | ∃ P ∈ 𝒦, e ∈ P.separated}

/-- **Definition 3.** The exceptional set `X(F)`: the vertices with at least an `a` fraction of
their edges in `F`. The paper uses `a = α`. -/
def exceptional (a : ℝ) (G : SimpleGraph V) (F : Finset (Sym2 V)) : Finset V :=
  {v | a * deg G v ≤ #{e ∈ F | v ∈ e}}

/-! ## Algorithm 1: greedy refinement selection -/

/-- The loop test of Algorithm 1: some atom of `𝒦` meets two relevant parts of `P` in at least `q`
vertices each. -/
def Splits (𝒦 : Finset (KPartition V k)) (rel : Finset (Fin k)) (q : ℝ) (P : KPartition V k) :
    Prop :=
  ∃ x : V, ∃ i ∈ rel, ∃ j ∈ rel, i ≠ j ∧
    q ≤ #(atom 𝒦 x ∩ P.part i) ∧ q ≤ #(atom 𝒦 x ∩ P.part j)

/-- **Algorithm 1**, the selections it can reach. It starts from nothing and may add any member of
`ℱ` that is not yet selected and passes the loop test. -/
inductive Selects (ℱ : Finset (KPartition V k)) (rel : KPartition V k → Finset (Fin k)) (q : ℝ) :
    Finset (KPartition V k) → Prop
  | start : Selects ℱ rel q ∅
  | step {𝒦 : Finset (KPartition V k)} {P : KPartition V k} :
      Selects ℱ rel q 𝒦 → P ∈ ℱ \ 𝒦 → Splits 𝒦 (rel P) q P → Selects ℱ rel q (insert P 𝒦)

/-- **Algorithm 1**, its possible outputs: a reachable selection at which the loop stops. -/
def IsSelection (ℱ : Finset (KPartition V k)) (rel : KPartition V k → Finset (Fin k)) (q : ℝ)
    (𝒦 : Finset (KPartition V k)) : Prop :=
  Selects ℱ rel q 𝒦 ∧ ∀ P ∈ ℱ \ 𝒦, ¬ Splits 𝒦 (rel P) q P

/-! ## Candidates -/

/-- **Definition 5.** The candidate family of `H` at accuracy `t`: the partitions whose cost in `H`
is at most `t` times the optimum of `H`. The paper's `𝒞_H` is `candidateFamily H 3 τ`. -/
def candidateFamily (H : WeightedGraph V) (k : ℕ) (t : ℝ) : Finset (KPartition V k) :=
  {P | wcost H P ≤ t * wMinKCut H k}

/-- The paper's `𝒞_{i,H}` for `i = 0, 1`: the candidates with exactly `i` singleton parts. -/
def candidatesWith (H : WeightedGraph V) (i : ℕ) : Finset (KPartition V 3) :=
  {P ∈ candidateFamily H 3 τ | #P.singletons = i}

/-- `P` has least cost among the 3-partitions with at least two singleton parts. -/
def IsBestTwoSingleton (G : SimpleGraph V) (P : KPartition V 3) : Prop :=
  2 ≤ #P.singletons ∧ ∀ Q : KPartition V 3, 2 ≤ #Q.singletons → cost G P ≤ cost G Q

/-- The conclusion of the covering lemmas. The family `ℱ` was given to Algorithm 1, which selected
`𝒦`; `E P` is the set of edges of the candidate `P` that has to be learned. -/
def IsCover (G : SimpleGraph V) (ℱ 𝒦 : Finset (KPartition V 3))
    (E : KPartition V 3 → Finset (Sym2 V)) : Prop :=
  let n := Fintype.card V
  let F := edges G ∩ mask 𝒦
  let X := exceptional α G F
  #F < 68 * n ∧ ∑ v ∈ X, deg G v < 4352 * n ∧
  (∀ P ∈ ℱ, ∀ e ∈ E P, e ∈ F ∨ ∃ v ∈ e, v ∈ X ∪ lowVerts G) ∧
  #(ℱ.biUnion E) < 4421 * n

/-! ## Algorithm 2: exact evaluation of the candidates -/

/-- **Algorithm 2**, the number computed for a candidate `P` with at most one singleton part, from
the degrees `d` and the recovered edge sets `F₀`, `F₁`, `F_Z`. -/
def evaluate (d : V → ℕ) (F₀ F₁ FZ : Finset (Sym2 V)) (P : KPartition V 3) : ℕ :=
  if P.singletons = ∅ then #((F₀ ∪ FZ) ∩ P.separated)
  else ∑ v ∈ P.isolated, d v + #((F₁ ∪ FZ) ∩ P.separatedLarge)

/-- **Algorithm 2**, its last line: `o` is a cheapest option, with its computed cost. The options
are the two-singleton optimum `best`, given with its cost, and the candidates with at most one
singleton part, with the costs `value`. -/
def IsCheapest (H : WeightedGraph V) (value : KPartition V 3 → ℕ) (best o : KPartition V 3 × ℕ) :
    Prop :=
  let 𝒞 := candidatesWith H 0 ∪ candidatesWith H 1
  (o = best ∨ o.1 ∈ 𝒞 ∧ o.2 = value o.1) ∧ o.2 ≤ best.2 ∧ ∀ P ∈ 𝒞, o.2 ≤ value P

end

namespace Statement

/-- **Lemma 10** (`lem:base-case`). -/
def base_case : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    minKCut G 3 ≤ nthDeg (deg G) 1 + secondDeg G ∧
    nthDeg (deg G) 1 + secondDeg G ≤ 2 * secondDeg G) ∧
  (∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ d : Fin n → ℕ, nthDeg d 2 ≤ 1 →
    ∃ q : ℕ, (q : ℝ) ≤ C * n * Real.log n ∧
      DetSolvable (fun G => deg G = d) (IsAnswer (k := 3)) q)

/-- **Lemma 11** (`lem:candidates`). -/
def candidates : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : WeightedGraph V),
    3 ≤ Fintype.card V → IsSparsifier γ G H →
      (∀ P : KPartition V 3, IsMinKCut G P → P ∈ candidateFamily H 3 τ) ∧
      (1 ≤ secondDeg G → ∀ P ∈ candidateFamily H 3 τ,
        (cost G P : ℝ) < minKCut G 3 + (secondDeg G : ℝ) / 8)

/-- **Lemma 12** (`lem:two-singletons`), returning the partition and its cost. "After the degrees
are known": the algorithm may depend on the degree table `d` and is run on graphs with degrees
`d`. -/
def two_singletons : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : Fin n → ℕ,
    DetSolvable (fun G => deg G = d)
      (fun G (o : KPartition (Fin n) 3 × ℕ) => IsBestTwoSingleton G o.1 ∧ o.2 = cost G o.1)
      (7 * (Nat.clog 2 n + 1) + 1)

/-- **Lemma 13** (`lem:selection-count`), for `k`-partitions and every threshold `q > 0`; the paper
has `k = 3` and `q = α D`. -/
def selection_count : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) (ℱ 𝒦 : Finset (KPartition V k))
    (rel : KPartition V k → Finset (Fin k)) (q : ℝ),
    0 < q → Selects ℱ rel q 𝒦 → (#𝒦 : ℝ) ≤ Fintype.card V / q

/-- **Lemma 14** (`lem:cover0`): no singleton part, all three parts relevant, all crossing edges
covered. -/
def cover0 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : WeightedGraph V)
    (𝒦 : Finset (KPartition V 3)), 3 ≤ Fintype.card V → 1 ≤ secondDeg G → IsSparsifier γ G H →
    IsSelection (candidatesWith H 0) (fun _ => univ) (α * secondDeg G) 𝒦 →
      IsCover G (candidatesWith H 0) 𝒦 (crossing G)

/-- **Lemma 15** (`lem:cover1`): one singleton part, the other two parts relevant, the edges
between those two parts covered. -/
def cover1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : WeightedGraph V)
    (𝒦 : Finset (KPartition V 3)), 3 ≤ Fintype.card V → 2 ≤ secondDeg G → IsSparsifier γ G H →
    IsSelection (candidatesWith H 1) KPartition.large (α * secondDeg G) 𝒦 →
      IsCover G (candidatesWith H 1) 𝒦 (fun P => edges G ∩ P.separatedLarge)

/-- **Lemma 17** (`lem:evaluate-correct`) and the caps after it. If `H` is a genuine sparsifier,
then the three edge sets that Algorithm 2 recovers are within its caps, and when they are recovered
exactly, its output is a minimum 3-cut with its exact cost. -/
def evaluate_correct : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : WeightedGraph V)
    (𝒦₀ 𝒦₁ : Finset (KPartition V 3)) (best : KPartition V 3 × ℕ),
    3 ≤ Fintype.card V → 2 ≤ secondDeg G → IsSparsifier γ G H →
    IsSelection (candidatesWith H 0) (fun _ => univ) (α * secondDeg G) 𝒦₀ →
    IsSelection (candidatesWith H 1) KPartition.large (α * secondDeg G) 𝒦₁ →
    IsBestTwoSingleton G best.1 → best.2 = cost G best.1 →
      let n := Fintype.card V
      let F₀ := edges G ∩ mask 𝒦₀
      let F₁ := edges G ∩ mask 𝒦₁
      let Z := exceptional α G F₀ ∪ exceptional α G F₁ ∪ lowVerts G
      let FZ := {e ∈ edges G | ∃ v ∈ e, v ∈ Z}
      #F₀ ≤ 68 * n ∧ #F₁ ≤ 68 * n ∧ #FZ ≤ 8705 * n ∧
      ∀ o, IsCheapest H (evaluate (deg G) F₀ F₁ FZ) best o → IsAnswer G o

/-- **Theorem 1** (`thm:min3`): a randomized algorithm that outputs a minimum 3-cut and its value,
with failure probability at most `n^{-c}` for any constant `c`, using `Õ(n)` cut queries. -/
def min3 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (C : ℝ) (a : ℕ), ∀ n : ℕ, 3 ≤ n →
    ∃ q : ℕ, (q : ℝ) ≤ C * n * Real.log n ^ a ∧
      RandSolvable (V := Fin n) AllGraphs (IsAnswer (k := 3)) ((n : ℝ) ^ (-c)) q

/-- The sentence after Theorem 1, `T_sp(n) + O(n log n)`: any algorithm that finds a
`1/256`-sparsifier with `Q` queries and error `ε` gives an algorithm for minimum 3-cut with
`Q + O(n log n)` queries and the same error. -/
def min3_relative : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ (Q : ℕ) (ε : ℝ),
    RandSolvable (V := Fin n) AllGraphs (IsSparsifier γ) ε Q →
      ∃ q : ℕ, (q : ℝ) ≤ Q + C * n * Real.log n ∧
        RandSolvable (V := Fin n) AllGraphs (IsAnswer (k := 3)) ε q

end Statement

end ExactKCut
