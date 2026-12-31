import ExactKCut.Proofs.Counting
import CutQueryComplexity.MatVecLowerBound.Averaging
import CutQueryComplexity.MatVecLowerBound.Simulation
import CommunicationComplexity.Information.Main
import CommunicationComplexity.Randomized.Minimax

/-!
# From cut queries to communication

Alice holds `x` and Bob holds `y`, and a graph `G x y` depends on both. If each cut query to `G x y`
can be answered with few bits, then a cut-query algorithm becomes a protocol. If its output also
tells whether `x` and `y` are disjoint, then the lower bound for set disjointness bounds the number
of queries. It is enough to simulate deterministic algorithms, by the minimax theorem.

The paper quotes the lower bound for disjointness from Razborov. The library proves it with an
explicit constant, by the information-complexity argument of Bar-Yossef, Jayram, Kumar and
Sivakumar.
-/

namespace ExactKCut

open Finset CutQueryComplexity CommunicationComplexity MatVecLowerBound

/-- A set of pairs `(i, j)` with `i, j < t`: one player's input for disjointness on `t²` bits. -/
abbrev Pairs (t : ℕ) : Type := Finset (Fin t × Fin t)

/-- The answer to a cut query on `m` vertices fits into `2 ⌈log₂ (m + 1)⌉` bits. -/
theorem cutSize_lt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    cutSize G S < 2 ^ (2 * bitLen (Fintype.card V)) := by
  refine lt_of_le_of_lt ?_ (sq_lt_two_pow_bitLen _)
  rw [cutSize_eq_sum, sq]
  refine (sum_le_card_nsmul _ _ _ fun v _ => (degIn_le_card G v _).trans (card_le_univ _)).trans ?_
  exact Nat.mul_le_mul_right _ (card_le_univ S)

/-- **Simulation.** After a protocol `pre`, both players know the answer to every query up to one
number of each player, and these numbers are below `2 ^ K`. Then a deterministic algorithm with `q`
queries becomes a protocol that sends at most `2 K` more bits per query. -/
theorem exists_protocol {X Y D I O : Type} (pre : Protocol X Y D) {K q : ℕ} (f : D → I → ℕ)
    {a : X → I → ℕ} {b : Y → I → ℕ} (ha : ∀ x i, a x i < 2 ^ K) (hb : ∀ y i, b y i < 2 ^ K)
    (T : DTree I ℕ O q) :
    ∃ π : Protocol X Y O, π.depth ≤ pre.depth + q * (K + K) ∧
      ∀ x y, π.run x y = T.eval fun i => f (pre.run x y) i + a x i + b y i := by
  refine ⟨pre.bind fun d => treeProtocol (fun i => (aliceNat K fun x => a x i).bind fun m =>
    (bobNat K fun y => b y i).map fun m' => f d i + m + m') T, ?_, fun x y => ?_⟩
  · refine Protocol.depth_bind_le _ _ fun d => depth_treeProtocol_le _ (fun i => ?_) T
    refine (Protocol.depth_bind_le _ _ fun m => ?_).trans
      (Nat.add_le_add_right (depth_aliceNat_le K _) K)
    rw [Protocol.depth_map]
    exact depth_bobNat_le K _
  · rw [Protocol.run_bind, run_treeProtocol]
    congr 1
    funext i
    simp [aliceNat, bobNat, Protocol.run_aliceSends, Protocol.run_bobSends, Protocol.run,
      decodeNat_encodeNat (ha x i), decodeNat_encodeNat (hb y i)]

/-- **The lower bound.** Suppose that a good output for `G x y` tells whether `x` and `y` are
disjoint, and that every deterministic algorithm with `q` queries, run on these graphs, becomes a
protocol with at most `c` bits. If some randomized algorithm with `q` queries and error `1/3` solves
the problem on these graphs, then `t² / 144 ≤ c`. -/
theorem sq_div_le_of_randSolvable {V O : Type} [Fintype V] [DecidableEq V]
    {𝒢 : SimpleGraph V → Prop} {Good : SimpleGraph V → O → Prop} {t q : ℕ} {c : ℝ}
    (h : RandSolvable 𝒢 Good (1 / 3) q) (hc : 0 ≤ c) {G : Pairs t → Pairs t → SimpleGraph V}
    (hG : ∀ x y, 𝒢 (G x y)) (dec : O → Bool)
    (hdec : ∀ x y o, Good (G x y) o → dec o = decide (Disjoint x y))
    (hsim : ∀ T : DTree (Finset V) ℕ O q, ∃ π : Protocol (Pairs t) (Pairs t) O,
      (π.depth : ℝ) ≤ c ∧ ∀ x y, π.run x y = T.eval (cutSize (G x y))) :
    (t : ℝ) ^ 2 / 144 ≤ c := by
  obtain ⟨T, hT⟩ := h
  -- a subset of `[t²]` is a set of pairs
  let e : Finset (Fin (t * t)) → Pairs t := fun x => x.map finProdFinEquiv.symm.toEmbedding
  -- for every distribution `ν` on the inputs, some deterministic algorithm errs with probability at
  -- most `1/3`; by the minimax theorem this gives a public-coin protocol
  have key : HasPublicCoinProtocol (Examples.disjointness (t * t)) (1 / 3) ⌊c⌋₊ := by
    refine hasPublicCoin_of_forall_hasDistributional fun ν _ => ⟨fun _ _ => trivial, ?_⟩
    obtain ⟨D, hD, -⟩ := RTree.exists_dtree_ge T
      (fun p : Finset (Fin (t * t)) × Finset (Fin (t * t)) => cutSize (G (e p.1) (e p.2)))
      (fun p => Good (G (e p.1) (e p.2))) univ ν.prob ν.nonneg
    obtain ⟨π, hπc, hπ⟩ := hsim D
    refine ⟨(π.comap e e).map dec, by simpa using Nat.le_floor hπc, ?_⟩
    have h1 : ∑ p, ν.prob p * (1 - 1 / 3) ≤ ∑ p, ν.prob p *
        T.successProb (cutSize (G (e p.1) (e p.2))) (Good (G (e p.1) (e p.2))) :=
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hT ⟨_, hG _ _⟩) (ν.nonneg p)
    have h2 : distErr (Examples.disjointness (t * t)) ν ((π.comap e e).map dec) ≤
        ∑ p, ν.prob p * (1 - (RTree.ofDeterministic D).successProb
          (cutSize (G (e p.1) (e p.2))) (Good (G (e p.1) (e p.2)))) := by
      refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg p)
      rw [RTree.successProb_ofDeterministic, Protocol.run_map, Protocol.run_comap, hπ]
      by_cases hg : Good (G (e p.1) (e p.2)) (D.eval (cutSize (G (e p.1) (e p.2))))
      · have : dec (D.eval (cutSize (G (e p.1) (e p.2)))) = decide (Disjoint p.1 p.2) := by
          rw [hdec _ _ _ hg]
          exact decide_eq_decide.mpr (disjoint_map _)
        simp [RTree.goodInd, hg, wrong, this]
      · simp only [RTree.goodInd, hg, ite_false, wrong]
        split_ifs <;> norm_num
    simp only [mul_sub, mul_one, sum_sub_distrib, ν.sum_eq_one, ← sum_mul] at h1 h2
    linarith
  have h1 := disjInformation_oneThird key
  have h2 := Nat.floor_le hc
  push_cast at h1
  nlinarith

end ExactKCut
