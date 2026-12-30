module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Module 2: Jammed-Phase Packing, Fractional Chromatic LP, and Finite `G(n, m)` Conditioning Core

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Companion Lean 4.37.0 module for Paper II (*The Chromatic Number of Dense Random Graphs:
Packing Transitions and Exact Formulas*), formalizing the exact finite-graph combinatorial,
linear-programming, Berge-acyclic integrality, top-layer deficit, and `G(n, p)` / `G(n, m)`
conditioning foundations of Sections `sec:saturated` and `sec:jammed` on genuine finite
`SimpleGraph (Fin n)` and Mathlib's `G.chromaticNumber`.

**Explicit Paper-Only Scope Boundary:** All asymptotic/probabilistic estimates in Paper II
(FKNP spread, stopped-history coupling, Arratia–Goldstein–Gordon TV bounds, independent-menu
Gaussian CLTs, second-order packing asymptotics, Neumann-series random matrix invertibility,
and uniform `o(n^{-4})` winner-conditioned embedding) remain paper-only and are NOT claimed here.
-/

@[expose] public section

namespace Paper2.JammedAndFractionalCore

open Finset
open scoped BigOperators Classical

/-! ## Section 1: Finite Graph Definitions, Packings, Fractional Colourings, and Dual Prices -/

/-- A vertex subset `I ⊆ Fin n` is independent in `G` if no two vertices of `I` are adjacent. -/
def isIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- The finite family `ℐ(G)` of all independent vertex subsets of `G`. -/
noncomputable def indepSets {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (isIndepSet G)

/-- The finite family `ℐ_s(G)` of all independent `s`-subsets of `G`. -/
noncomputable def indepSetsOfSize {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) :
    Finset (Finset (Fin n)) :=
  (indepSets G).filter (fun I => I.card = s)

/-- Upper bound `α(G) ≤ a` on the independence number of `G`. -/
def indepNumBounded {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) : Prop :=
  ∀ I ∈ indepSets G, I.card ≤ a

/-- A family `M` of vertex subsets is pairwise vertex-disjoint. -/
def isDisjointFamily {n : ℕ} (M : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

/-- A pairwise vertex-disjoint family of independent sets in `G`. -/
def isIndepPacking {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n))) : Prop :=
  isDisjointFamily M ∧ ∀ I ∈ M, isIndepSet G I

/-- A pairwise vertex-disjoint family of independent `s`-sets in `G`. -/
def isSizePacking {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ)
    (M : Finset (Finset (Fin n))) : Prop :=
  isIndepPacking G M ∧ ∀ I ∈ M, I.card = s

/-- Residual vertices `[n] \ ⋃ M` uncovered by a family `M`. -/
def residualPool {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ \ M.biUnion id

/-- Exact maximum integer packing (matching) number `ν(ℋ)` of a finite hypergraph `ℋ` on `Fin n`. -/
noncomputable def hyperPackNum {n : ℕ} (ℋ : Finset (Finset (Fin n))) : ℕ :=
  (ℋ.powerset.filter isDisjointFamily).sup Finset.card

/-- Exact maximum number `ν_s(G)` of pairwise disjoint independent `s`-sets in `G`. -/
noncomputable def packNum {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  hyperPackNum (indepSetsOfSize G s)

/-- Maximum number `ν_s(G[R])` of pairwise disjoint independent `s`-sets contained inside `R`. -/
noncomputable def packNumIn {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (s : ℕ) : ℕ :=
  hyperPackNum ((indepSetsOfSize G s).filter (fun I => I ⊆ R))

/-- Jammed-phase weighted top-two packing optimum
`w^*(G) = max { 2|ℐ_a| + |ℐ_b| : ℐ_a ∪ ℐ_b pairwise disjoint independent a-, b-sets in G }`
(Paper II Section `sec:jammed`, eq. (316)). Intended for `b < a`. -/
noncomputable def weightedTopTwo {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) : ℕ :=
  ((indepSetsOfSize G a ∪ indepSetsOfSize G b).powerset.filter isDisjointFamily).sup
    (fun M => 2 * (M.filter (fun I => I.card = a)).card + (M.filter (fun I => I.card = b)).card)

/-- A fractional colouring of `G`: nonnegative weights `y(I)` supported on independent sets `I ∈ ℐ(G)`
covering every vertex `v ∈ Fin n` with total weight at least `1`. -/
def IsFracColoring {n : ℕ} (G : SimpleGraph (Fin n)) (y : Finset (Fin n) → ℝ) : Prop :=
  (∀ I, 0 ≤ y I) ∧
  (∀ I, ¬ isIndepSet G I → y I = 0) ∧
  (∀ v : Fin n, (1 : ℝ) ≤ ∑ I ∈ indepSets G, if v ∈ I then y I else 0)

/-- Total weight `∑_{I ∈ ℐ(G)} y(I)` of a fractional colouring. -/
noncomputable def fracColorWeight {n : ℕ} (G : SimpleGraph (Fin n))
    (y : Finset (Fin n) → ℝ) : ℝ :=
  ∑ I ∈ indepSets G, y I

/-- Exact fractional chromatic number `χ_f(G) = inf { ∑_I y(I) : y is a fractional colouring }`. -/
noncomputable def fracChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sInf { t : ℝ | ∃ y, IsFracColoring G y ∧ fracColorWeight G y = t }

/-- A fractional dual-price function `w : Fin n → ℝ_{≥ 0}` with `∑_{v ∈ I} w(v) ≤ 1` for every
independent set `I ∈ ℐ(G)`. -/
def IsFracDualPrice {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) : Prop :=
  (∀ v : Fin n, 0 ≤ w v) ∧
  (∀ I ∈ indepSets G, ∑ v ∈ I, w v ≤ 1)

/-- Dual objective `∑_v w(v)` of a fractional dual-price function. -/
def dualPriceSum {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ v : Fin n, w v

/-- A fractional packing (matching) of a finite hypergraph `ℋ`: nonnegative weights `z` supported on
`ℋ` with vertex loads `∑_{I ∈ ℋ, v ∈ I} z(I) ≤ 1` for every vertex `v`. -/
def IsHyperFracPacking {n : ℕ} (ℋ : Finset (Finset (Fin n))) (z : Finset (Fin n) → ℝ) : Prop :=
  (∀ I, 0 ≤ z I) ∧
  (∀ I, I ∉ ℋ → z I = 0) ∧
  (∀ v : Fin n, ∑ I ∈ ℋ, (if v ∈ I then z I else 0) ≤ 1)

/-- Total weight `∑_{I ∈ ℋ} z(I)` of a fractional hypergraph packing. -/
noncomputable def hyperFracPackWeight {n : ℕ} (ℋ : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) : ℝ :=
  ∑ I ∈ ℋ, z I

/-- Exact fractional packing number `ν^*(ℋ)` of a finite hypergraph `ℋ`. -/
noncomputable def hyperFracPackNum {n : ℕ} (ℋ : Finset (Finset (Fin n))) : ℝ :=
  sSup { t : ℝ | ∃ z, IsHyperFracPacking ℋ z ∧ hyperFracPackWeight ℋ z = t }

/-- Fractional `s`-packing number `ν_s^*(G)` of independent `s`-sets in `G`. -/
noncomputable def fracPackNum {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℝ :=
  hyperFracPackNum (indepSetsOfSize G s)

/-- Vertex–hyperedge bipartite incidence graph `B(ℋ)` on `Fin n ⊕ { e // e ∈ ℋ }`. -/
def incidenceGraph {n : ℕ} (ℋ : Finset (Finset (Fin n))) :
    SimpleGraph (Fin n ⊕ { e : Finset (Fin n) // e ∈ ℋ }) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => v ∈ e.1
    | Sum.inr e, Sum.inl v => v ∈ e.1
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

/-- A finite hypergraph `ℋ` is Berge-acyclic if its incidence bipartite graph `B(ℋ)` is acyclic. -/
def IsBergeAcyclic {n : ℕ} (ℋ : Finset (Finset (Fin n))) : Prop :=
  (incidenceGraph ℋ).IsAcyclic

/-- Primal feasibility for Paper II Proposition `prop:jam-lp`'s weighted `(a, b)`-packing LP:
nonnegative weights on `𝒜 ∪ ℬ` with vertex loads `≤ 1`. -/
def IsJammedFracPacking {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ)
    (x : Finset (Fin n) → ℝ) : Prop :=
  (∀ W, 0 ≤ x W) ∧
  (∀ W, W ∉ indepSetsOfSize G a ∪ indepSetsOfSize G b → x W = 0) ∧
  (∀ v : Fin n, ∑ W ∈ indepSetsOfSize G a ∪ indepSetsOfSize G b,
    (if v ∈ W then x W else 0) ≤ 1)

/-- Primal objective `2 ∑_{W ∈ 𝒜} x_W + ∑_{W ∈ ℬ} x_W` of Paper II Proposition `prop:jam-lp`. -/
noncomputable def jammedPrimalObj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ)
    (x : Finset (Fin n) → ℝ) : ℝ :=
  2 * (∑ W ∈ indepSetsOfSize G a, x W) + ∑ W ∈ indepSetsOfSize G b, x W

/-- Dual feasibility for Paper II Proposition `prop:jam-lp`: nonnegative vertex prices `y_v ≥ 0`
with `∑_{v ∈ W} y_v ≥ 2` for present `a`-sets `W` and `∑_{v ∈ W} y_v ≥ 1` for present `b`-sets. -/
def IsJammedFracDual {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) (y : Fin n → ℝ) : Prop :=
  (∀ v : Fin n, 0 ≤ y v) ∧
  (∀ W ∈ indepSetsOfSize G a, (2 : ℝ) ≤ ∑ v ∈ W, y v) ∧
  (∀ W ∈ indepSetsOfSize G b, (1 : ℝ) ≤ ∑ v ∈ W, y v)

/-- All non-diagonal unordered vertex pairs in `Fin n` (edges of `K_n`). -/
noncomputable def edgePairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

/-- Construct a `SimpleGraph (Fin n)` from a `Finset` of unordered pairs. -/
def graphOfFinset {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

/-- Exact `G(n, p)` probability weight on `SimpleGraph (Fin n)`. -/
noncomputable def gnpWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)

/-- Exact `G(n, p)` probability of an event `E` on `SimpleGraph (Fin n)`. -/
noncomputable def gnpProb (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter E, gnpWeight n p G

/-- All simple graphs on `Fin n` with exactly `m` edges. -/
noncomputable def graphsWithEdges (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => G.edgeFinset.card = m)

/-- Exact uniform `G(n, m)` probability of an event `E` on `SimpleGraph (Fin n)`. -/
noncomputable def gnmProb (n m : ℕ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  (((graphsWithEdges n m).filter E).card : ℝ) / ((n.choose 2).choose m : ℝ)

/-- Conditional `G(n, m)` probability `P_{G_m}(F | C) = P_{G_m}(F ∧ C) / P_{G_m}(C)`. -/
noncomputable def gnmCondProb (n m : ℕ) (C F : SimpleGraph (Fin n) → Prop) : ℝ :=
  gnmProb n m (fun G => F G ∧ C G) / gnmProb n m C

/-- All non-diagonal unordered pairs with both endpoints inside a vertex subset `I`. -/
noncomputable def internalPairsOfSet {n : ℕ} (I : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (edgePairs n).filter (fun e => ∀ v ∈ e, v ∈ I)

/-- Union of all internal vertex pairs across blocks of a family `M`. -/
noncomputable def internalPairs {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  M.biUnion internalPairsOfSet

/-- Event that every block `I ∈ M` is an independent set in `G`. -/
def allIndep {n : ℕ} (M : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ I ∈ M, isIndepSet G I

/-- Event that the entire top `a`-layer of present independent `a`-sets equals `A₀`. -/
def topLayerEq {n : ℕ} (a : ℕ) (A₀ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n)) : Prop :=
  indepSetsOfSize G a = A₀

/-! ### Private Helpers -/

private lemma mem_indepSets_iff {n : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)} :
    I ∈ indepSets G ↔ isIndepSet G I := by
  simp [indepSets]

private lemma mem_indepSetsOfSize_iff {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ}
    {I : Finset (Fin n)} :
    I ∈ indepSetsOfSize G s ↔ isIndepSet G I ∧ I.card = s := by
  simp [indepSetsOfSize, indepSets]

private lemma isIndepSet_subset {n : ℕ} {G : SimpleGraph (Fin n)} {I J : Finset (Fin n)}
    (hJI : J ⊆ I) (hI : isIndepSet G I) : isIndepSet G J :=
  fun u hu v hv => hI u (hJI hu) v (hJI hv)

private lemma isIndepSet_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    isIndepSet G {v} := by
  intro u hu w hw
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
  exact G.loopless.1 v

private lemma card_biUnion_disjoint {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : isDisjointFamily M) :
    (M.biUnion id).card = ∑ I ∈ M, I.card :=
  Finset.card_biUnion (fun A hA B hB hne => hM A hA B hB hne)

private lemma hyperPackNum_ge_card {n : ℕ} {ℋ : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n))} (hMsub : M ⊆ ℋ) (hMdisj : isDisjointFamily M) :
    M.card ≤ hyperPackNum ℋ := by
  unfold hyperPackNum
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMsub, hMdisj⟩)

private lemma exists_max_hyperPack {n : ℕ} (ℋ : Finset (Finset (Fin n))) :
    ∃ M ⊆ ℋ, isDisjointFamily M ∧ M.card = hyperPackNum ℋ := by
  set S := ℋ.powerset.filter isDisjointFamily
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rcases Finset.mem_filter.mp hMS with ⟨hMpow, hMdisj⟩
  exact ⟨M, Finset.mem_powerset.mp hMpow, hMdisj, hMmax.symm⟩

private lemma exists_max_packNum {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) :
    ∃ M, isSizePacking G s M ∧ M.card = packNum G s := by
  obtain ⟨M, hsub, hdisj, hcard⟩ := exists_max_hyperPack (indepSetsOfSize G s)
  refine ⟨M, ⟨⟨hdisj, ?_⟩, ?_⟩, hcard⟩
  · intro I hI; exact (mem_indepSetsOfSize_iff.mp (hsub hI)).1
  · intro I hI; exact (mem_indepSetsOfSize_iff.mp (hsub hI)).2

private lemma packNum_mul_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) :
    s * packNum G s ≤ n := by
  obtain ⟨M, ⟨⟨hdisj, _⟩, hsz⟩, hcard⟩ := exists_max_packNum G s
  have hsum : (M.biUnion id).card = s * M.card := by
    rw [card_biUnion_disjoint hdisj]
    calc ∑ I ∈ M, I.card = ∑ _I ∈ M, s := Finset.sum_congr rfl fun I hI => hsz I hI
      _ = M.card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ = s * M.card := Nat.mul_comm _ _
  have hle : (M.biUnion id).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (M.biUnion id)
  rw [← hcard]
  omega

private lemma weightedTopTwo_le_n {n : ℕ} (G : SimpleGraph (Fin n)) {a b : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hba : b < a) :
    weightedTopTwo G a b ≤ n := by
  unfold weightedTopTwo
  refine Finset.sup_le fun M hM => ?_
  rcases Finset.mem_filter.mp hM with ⟨_, hdisj⟩
  set Ma := M.filter (fun I => I.card = a)
  set Mb := M.filter (fun I => I.card = b)
  have hdisj_ab : Disjoint Ma Mb := by
    rw [Finset.disjoint_left]
    intro I hIa hIb
    have haI := (Finset.mem_filter.mp hIa).2
    have hbI := (Finset.mem_filter.mp hIb).2
    omega
  have hunion : Ma ∪ Mb ⊆ M :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_le : 2 * Ma.card + Mb.card ≤ ∑ I ∈ Ma ∪ Mb, I.card := by
    rw [Finset.sum_union hdisj_ab]
    have h1 : 2 * Ma.card ≤ ∑ I ∈ Ma, I.card := by
      calc 2 * Ma.card = ∑ _I ∈ Ma, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ I ∈ Ma, I.card := Finset.sum_le_sum fun I hI => by
            rw [(Finset.mem_filter.mp hI).2]; exact ha
    have h2 : Mb.card ≤ ∑ I ∈ Mb, I.card := by
      calc Mb.card = ∑ _I ∈ Mb, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ I ∈ Mb, I.card := Finset.sum_le_sum fun I hI => by
            rw [(Finset.mem_filter.mp hI).2]; exact hb
    omega
  have hsum_le : ∑ I ∈ Ma ∪ Mb, I.card ≤ ∑ I ∈ M, I.card :=
    Finset.sum_le_sum_of_subset hunion
  have hbi : ∑ I ∈ M, I.card = (M.biUnion id).card := (card_biUnion_disjoint hdisj).symm
  have huniv : (M.biUnion id).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (M.biUnion id)
  omega

private lemma nat_ceil_div_eq (m d : ℕ) (hd : 1 ≤ d) :
    Nat.ceil ((m : ℝ) / (d : ℝ)) = (m + d - 1) / d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : (m : ℝ) / (d : ℝ) ≤ (((m + d - 1) / d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    have hnat : m ≤ ((m + d - 1) / d) * d := by
      have hdiv := Nat.div_add_mod (m + d - 1) d
      have hmod : (m + d - 1) % d < d := Nat.mod_lt _ (by omega)
      rw [Nat.mul_comm] at hdiv
      omega
    exact_mod_cast hnat
  refine le_antisymm (Nat.ceil_le.mpr hle) ?_
  by_contra hlt
  push Not at hlt
  have hle1 : Nat.ceil ((m : ℝ) / (d : ℝ)) + 1 ≤ (m + d - 1) / d := hlt
  have hnat_lt : Nat.ceil ((m : ℝ) / (d : ℝ)) * d < m := by
    have hmul : (Nat.ceil ((m : ℝ) / (d : ℝ)) + 1) * d ≤ (m + d - 1) / d * d :=
      Nat.mul_le_mul_right d hle1
    have hdiv_le : (m + d - 1) / d * d ≤ m + d - 1 := Nat.div_mul_le_self _ _
    have hadd : (Nat.ceil ((m : ℝ) / (d : ℝ)) + 1) * d =
        Nat.ceil ((m : ℝ) / (d : ℝ)) * d + d := by ring
    omega
  have hreal_le : (m : ℝ) / (d : ℝ) ≤ (Nat.ceil ((m : ℝ) / (d : ℝ)) : ℝ) := Nat.le_ceil _
  have hreal_mul : (m : ℝ) ≤ (Nat.ceil ((m : ℝ) / (d : ℝ)) : ℝ) * d :=
    (div_le_iff₀ hd_pos).mp hreal_le
  have hnat_le : m ≤ Nat.ceil ((m : ℝ) / (d : ℝ)) * d := by exact_mod_cast hreal_mul
  omega

private lemma nat_le_ceil_div_iff (m d k : ℕ) (hd : 1 ≤ d) :
    (m + d - 1) / d ≤ k ↔ m ≤ d * k := by
  constructor
  · intro h
    have hmul : (m + d - 1) / d * d ≤ k * d := Nat.mul_le_mul_right d h
    have hdiv := Nat.div_add_mod (m + d - 1) d
    have hmod : (m + d - 1) % d < d := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hdiv
    rw [Nat.mul_comm k d] at hmul
    omega
  · intro h
    have h1 : m + d - 1 ≤ d * k + (d - 1) := by omega
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr h1

private lemma fracColorWeight_set_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) :
    { t : ℝ | ∃ y, IsFracColoring G y ∧ fracColorWeight G y = t }.Nonempty := by
  let y : Finset (Fin n) → ℝ := fun I => if ∃ v : Fin n, I = {v} then 1 else 0
  refine ⟨fracColorWeight G y, y, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro I; simp only [y]; split_ifs <;> norm_num
  · intro I hnot
    simp only [y]
    split_ifs with h
    · rcases h with ⟨v, rfl⟩
      exact absurd (isIndepSet_singleton G v) hnot
    · rfl
  · intro v
    have hv_mem : ({v} : Finset (Fin n)) ∈ indepSets G :=
      mem_indepSets_iff.mpr (isIndepSet_singleton G v)
    have hsingle := Finset.single_le_sum
      (f := fun I => if v ∈ I then y I else 0)
      (fun I _ => by simp only [y]; split_ifs <;> norm_num) hv_mem
    have hv_eq : (if v ∈ ({v} : Finset (Fin n)) then y {v} else 0) = 1 := by simp [y]
    linarith

private lemma fracColorWeight_set_bddBelow {n : ℕ} (G : SimpleGraph (Fin n)) :
    BddBelow { t : ℝ | ∃ y, IsFracColoring G y ∧ fracColorWeight G y = t } := by
  refine ⟨0, ?_⟩
  rintro t ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun I _ => hy.1 I

private lemma hyperFracPackWeight_set_nonempty {n : ℕ} (ℋ : Finset (Finset (Fin n))) :
    { t : ℝ | ∃ z, IsHyperFracPacking ℋ z ∧ hyperFracPackWeight ℋ z = t }.Nonempty :=
  ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩, by
    simp [hyperFracPackWeight]⟩

private lemma hyperFracPackWeight_le_n {n : ℕ} {ℋ : Finset (Finset (Fin n))}
    (hne : ∀ e ∈ ℋ, e.Nonempty) {z : Finset (Fin n) → ℝ} (hz : IsHyperFracPacking ℋ z) :
    hyperFracPackWeight ℋ z ≤ (n : ℝ) := by
  calc hyperFracPackWeight ℋ z
      = ∑ I ∈ ℋ, z I := rfl
    _ ≤ ∑ I ∈ ℋ, (I.card : ℝ) * z I := by
        refine Finset.sum_le_sum fun I hI => ?_
        have h1 : (1 : ℝ) ≤ (I.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr (hne I hI))
        nlinarith [hz.1 I]
    _ = ∑ I ∈ ℋ, ∑ v : Fin n, (if v ∈ I then z I else 0) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.univ.filter (fun v : Fin n => v ∈ I)) = I := by ext v; simp
        rw [hfilt]
    _ = ∑ v : Fin n, ∑ I ∈ ℋ, (if v ∈ I then z I else 0) := Finset.sum_comm
    _ ≤ ∑ _v : Fin n, (1 : ℝ) := Finset.sum_le_sum fun v _ => hz.2.2 v
    _ = (n : ℝ) := by simp

private lemma hyperFracPackWeight_set_bddAbove {n : ℕ} {ℋ : Finset (Finset (Fin n))}
    (hne : ∀ e ∈ ℋ, e.Nonempty) :
    BddAbove { t : ℝ | ∃ z, IsHyperFracPacking ℋ z ∧ hyperFracPackWeight ℋ z = t } := by
  refine ⟨(n : ℝ), ?_⟩
  rintro t ⟨z, hz, rfl⟩
  exact hyperFracPackWeight_le_n hne hz

private lemma hyperPackNum_le_hyperFracPackNum {n : ℕ} {ℋ : Finset (Finset (Fin n))}
    (hne : ∀ e ∈ ℋ, e.Nonempty) :
    (hyperPackNum ℋ : ℝ) ≤ hyperFracPackNum ℋ := by
  obtain ⟨M, hsub, hdisj, hcard⟩ := exists_max_hyperPack ℋ
  let z : Finset (Fin n) → ℝ := fun I => if I ∈ M then 1 else 0
  have hz : IsHyperFracPacking ℋ z := by
    refine ⟨fun I => by simp only [z]; split_ifs <;> norm_num, ?_, ?_⟩
    · intro I hnot
      have hnotM : I ∉ M := fun hM => hnot (hsub hM)
      simp [z, hnotM]
    · intro v
      by_cases hex : ∃ I ∈ M, v ∈ I
      · rcases hex with ⟨I₀, hI₀M, hvI₀⟩
        have hsum_eq : ∑ I ∈ ℋ, (if v ∈ I then z I else 0) = 1 := by
          rw [Finset.sum_eq_single I₀]
          · simp [z, hI₀M, hvI₀]
          · intro I _ hneI
            by_cases hIM : I ∈ M
            · have hvnot : v ∉ I :=
                Finset.disjoint_left.mp (hdisj I₀ hI₀M I hIM hneI.symm) hvI₀
              simp [hvnot]
            · simp [z, hIM]
          · intro hnot; exact absurd (hsub hI₀M) hnot
        linarith
      · have hzero : ∑ I ∈ ℋ, (if v ∈ I then z I else 0) = 0 := by
          refine Finset.sum_eq_zero fun I _ => ?_
          by_cases hIM : I ∈ M
          · have hvnot : v ∉ I := fun hv => hex ⟨I, hIM, hv⟩
            simp [hvnot]
          · simp [z, hIM]
        linarith
  have hw : hyperFracPackWeight ℋ z = (M.card : ℝ) := by
    unfold hyperFracPackWeight
    simp only [z, ← Finset.sum_filter]
    have hfilt : ℋ.filter (fun I => I ∈ M) = M := by
      ext I; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hcard, ← hw]
  exact le_csSup (hyperFracPackWeight_set_bddAbove hne) ⟨z, hz, rfl⟩

private lemma chromaticNumber_ne_top_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber ≠ ⊤ :=
  SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨n, by
    simpa [Fintype.card_fin] using G.colorable_of_fintype⟩

private lemma chromaticNumber_eq_toNat_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞) :=
  (ENat.natCast_toNat (chromaticNumber_ne_top_fin G)).symm

private lemma exists_optimal_coloring {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nonempty (G.Coloring (Fin G.chromaticNumber.toNat)) :=
  G.colorable_chromaticNumber_of_fintype

private lemma colorClass_isIndepSet {n k : ℕ} {G : SimpleGraph (Fin n)}
    (c : G.Coloring (Fin k)) (j : Fin k) :
    isIndepSet G (Finset.univ.filter (fun v : Fin n => c v = j)) := by
  intro u hu v hv hadj
  have hcu : c u = j := (Finset.mem_filter.mp hu).2
  have hcv : c v = j := (Finset.mem_filter.mp hv).2
  exact c.valid hadj (hcu.trans hcv.symm)

private lemma coloring_extend_with_packing {n k : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Finset (Fin n))} (hM : isIndepPacking G M)
    (hres : (G.induce (residualPool M : Set (Fin n))).Colorable k) :
    G.Colorable (k + M.card) := by
  obtain ⟨cR⟩ := hres
  let eM : { I : Finset (Fin n) // I ∈ M } ≃ Fin M.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe M)
  have hcov : ∀ v : Fin n, v ∉ residualPool M → ∃ I ∈ M, v ∈ I := by
    intro v hv
    simp only [residualPool, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
      Finset.mem_biUnion, id_eq] at hv
    exact hv
  refine ⟨SimpleGraph.Coloring.mk (fun v =>
    if hv : v ∈ residualPool M then
      ⟨(cR ⟨v, hv⟩).1, Nat.lt_of_lt_of_le (cR ⟨v, hv⟩).2 (Nat.le_add_right k M.card)⟩
    else
      let I := Classical.choose (hcov v hv)
      let hI := (Classical.choose_spec (hcov v hv)).1
      ⟨k + (eM ⟨I, hI⟩).1, Nat.add_lt_add_left (eM ⟨I, hI⟩).2 k⟩) ?_⟩
  intro u v hadj heq
  by_cases hu : u ∈ residualPool M <;> by_cases hv : v ∈ residualPool M
  · simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    have hval : cR ⟨u, hu⟩ = cR ⟨v, hv⟩ := Fin.ext heq
    exact cR.valid (show (G.induce (residualPool M : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj) hval
  · simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    have hlt := (cR ⟨u, hu⟩).2
    omega
  · simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    have hlt := (cR ⟨v, hv⟩).2
    omega
  · simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    have heq' : (eM ⟨Classical.choose (hcov u hu), (Classical.choose_spec (hcov u hu)).1⟩) =
        (eM ⟨Classical.choose (hcov v hv), (Classical.choose_spec (hcov v hv)).1⟩) :=
      Fin.ext (Nat.add_left_cancel heq)
    have hIeq : Classical.choose (hcov u hu) = Classical.choose (hcov v hv) :=
      congrArg Subtype.val (eM.injective heq')
    have huI : u ∈ Classical.choose (hcov u hu) := (Classical.choose_spec (hcov u hu)).2
    have hvI : v ∈ Classical.choose (hcov u hu) := hIeq ▸ (Classical.choose_spec (hcov v hv)).2
    exact hM.2 _ (Classical.choose_spec (hcov u hu)).1 u huI v hvI hadj

private lemma mem_edgePairs_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ edgePairs n ↔ ¬ e.IsDiag := by
  simp [edgePairs]

private lemma edgeFinset_subset_edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset ⊆ edgePairs n := by
  intro e he
  exact mem_edgePairs_iff.mpr (G.not_isDiag_of_mem_edgeFinset he)

private lemma card_edgePairs (n : ℕ) : (edgePairs n).card = n.choose 2 := by
  simpa [edgePairs] using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

private lemma edgeFinset_graphOfFinset {n : ℕ} {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) :
    (graphOfFinset E).edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, graphOfFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Finset.mem_coe]
  exact ⟨fun h => h.1, fun he => ⟨he, mem_edgePairs_iff.mp (hE he)⟩⟩

private lemma graphOfFinset_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphOfFinset G.edgeFinset = G := by
  simp [graphOfFinset, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

private noncomputable def simpleGraphEquivPowerset (n : ℕ) :
    SimpleGraph (Fin n) ≃ { E : Finset (Sym2 (Fin n)) // E ∈ (edgePairs n).powerset } where
  toFun G := ⟨G.edgeFinset, Finset.mem_powerset.mpr (edgeFinset_subset_edgePairs G)⟩
  invFun E := graphOfFinset E.1
  left_inv G := graphOfFinset_edgeFinset G
  right_inv E := Subtype.ext (edgeFinset_graphOfFinset (Finset.mem_powerset.mp E.2))

private lemma gnpWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : SimpleGraph (Fin n)) : 0 ≤ gnpWeight n p G := by
  unfold gnpWeight
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma card_graphsWithEdges (n m : ℕ) :
    (graphsWithEdges n m).card = (n.choose 2).choose m := by
  have hbij : (graphsWithEdges n m).card = ((edgePairs n).powersetCard m).card := by
    refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
    · intro G hG
      rw [Finset.mem_powersetCard]
      exact ⟨edgeFinset_subset_edgePairs G, (Finset.mem_filter.mp hG).2⟩
    · intro G₁ _ G₂ _ hEq
      rw [← graphOfFinset_edgeFinset G₁, ← graphOfFinset_edgeFinset G₂, hEq]
    · intro E hE
      rw [Finset.mem_powersetCard] at hE
      refine ⟨graphOfFinset E, ?_, edgeFinset_graphOfFinset hE.1⟩
      rw [graphsWithEdges, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [edgeFinset_graphOfFinset hE.1, hE.2]⟩
  rw [hbij, Finset.card_powersetCard, card_edgePairs]

private lemma gnpProb_slice_eq (n m : ℕ) (p : ℝ) :
    gnpProb n p (fun G => G.edgeFinset.card = m) =
      ((n.choose 2).choose m : ℝ) * p ^ m * (1 - p) ^ (n.choose 2 - m) := by
  unfold gnpProb
  have h2 : ∑ G ∈ graphsWithEdges n m, gnpWeight n p G =
      ∑ _G ∈ graphsWithEdges n m, p ^ m * (1 - p) ^ (n.choose 2 - m) := by
    refine Finset.sum_congr rfl fun G hG => ?_
    have hm : G.edgeFinset.card = m := (Finset.mem_filter.mp hG).2
    unfold gnpWeight; rw [hm]
  have h3 : ∑ _G ∈ graphsWithEdges n m, p ^ m * (1 - p) ^ (n.choose 2 - m) =
      ((n.choose 2).choose m : ℝ) * p ^ m * (1 - p) ^ (n.choose 2 - m) := by
    rw [Finset.sum_const, card_graphsWithEdges, nsmul_eq_mul, mul_assoc]
  trans (∑ G ∈ graphsWithEdges n m, gnpWeight n p G)
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext G; simp [graphsWithEdges]
  · exact h2.trans h3

private lemma gnpProb_slice_pos {n m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm : m ≤ n.choose 2) :
    0 < gnpProb n p (fun G => G.edgeFinset.card = m) := by
  rw [gnpProb_slice_eq]
  have hch : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have h1p : 0 < 1 - p := by linarith
  positivity

private lemma powerset_bernoulli_sum {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ) :
    ∑ E ∈ S.powerset, p ^ E.card * (1 - p) ^ (S.card - E.card) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ E ∈ S.powerset, p ^ E.card * (1 - p) ^ ((insert a S).card - E.card) =
            (1 - p) * ∑ E ∈ S.powerset, p ^ E.card * (1 - p) ^ (S.card - E.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun E hE => ?_
          have hle : E.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
          have hsub : (insert a S).card - E.card = (S.card - E.card) + 1 := by
            rw [Finset.card_insert_of_notMem ha]; omega
          rw [hsub, pow_succ]; ring
        have h2 : ∑ E ∈ S.powerset,
            p ^ (insert a E).card * (1 - p) ^ ((insert a S).card - (insert a E).card) =
            p * ∑ E ∈ S.powerset, p ^ E.card * (1 - p) ^ (S.card - E.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun E hE => ?_
          have haE : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
          rw [Finset.card_insert_of_notMem haE, Finset.card_insert_of_notMem ha,
            Nat.add_sub_add_right, pow_succ]; ring
        rw [h1, h2, ih]; ring
      · intro E₁ hE₁ E₂ hE₂ heq
        have ha₁ : a ∉ E₁ := fun h => ha (Finset.mem_powerset.mp hE₁ h)
        have ha₂ : a ∉ E₂ := fun h => ha (Finset.mem_powerset.mp hE₂ h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    · rw [Finset.disjoint_left]
      intro T hT hTim
      rcases Finset.mem_image.mp hTim with ⟨E, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a E))

private lemma gnpProb_univ (n : ℕ) (p : ℝ) : gnpProb n p (fun _ => True) = 1 := by
  unfold gnpProb
  trans (∑ G : SimpleGraph (Fin n), gnpWeight n p G)
  · exact Finset.sum_congr (by ext G; simp) (fun _ _ => rfl)
  · have heq : ∑ G : SimpleGraph (Fin n), gnpWeight n p G =
        ∑ E ∈ (edgePairs n).powerset, p ^ E.card * (1 - p) ^ ((edgePairs n).card - E.card) := by
      rw [← Finset.sum_attach (edgePairs n).powerset]
      refine Fintype.sum_equiv (simpleGraphEquivPowerset n) _ _ fun G => ?_
      simp [simpleGraphEquivPowerset, gnpWeight, card_edgePairs]
    rw [heq]
    exact powerset_bernoulli_sum (edgePairs n) p

/-! ## Section 2: Fractional Colourings, Weak LP Duality, and Chromatic Bounds -/

/-- **Theorem 1 (Proper-to-Fractional Colouring Embedding).**
Every proper `k`-colouring `c : G.Coloring (Fin k)` induces a fractional colouring `y` of `G`
with exact total weight `k` and exact vertex coverage `1` at every vertex. -/
theorem proper_coloring_gives_fracColoring {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) :
    ∃ y : Finset (Fin n) → ℝ,
      IsFracColoring G y ∧
      fracColorWeight G y = (k : ℝ) ∧
      ∀ v : Fin n, (∑ I ∈ indepSets G, if v ∈ I then y I else 0) = 1 := by
  let cls : Fin k → Finset (Fin n) := fun j => Finset.univ.filter (fun v => c v = j)
  let y : Finset (Fin n) → ℝ :=
    fun I => ((Finset.univ : Finset (Fin k)).filter (fun j => cls j = I)).card
  have hcls_mem : ∀ j : Fin k, cls j ∈ indepSets G :=
    fun j => mem_indepSets_iff.mpr (colorClass_isIndepSet c j)
  have hcov : ∀ v : Fin n, (∑ I ∈ indepSets G, if v ∈ I then y I else 0) = 1 := by
    intro v
    have hv_in : v ∈ cls (c v) := by simp [cls]
    rw [Finset.sum_eq_single (cls (c v))]
    · simp only [hv_in, ↓reduceIte, y]
      have huniq : (Finset.univ : Finset (Fin k)).filter (fun j => cls j = cls (c v)) = {c v} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro heq
          have hvj : v ∈ cls j := heq ▸ hv_in
          exact ((Finset.mem_filter.mp hvj).2).symm
        · intro rfl; rfl
      rw [huniq, Finset.card_singleton]; norm_num
    · intro I _ hne
      by_cases hvI : v ∈ I
      · simp only [hvI, ↓reduceIte, y]
        have hemp : (Finset.univ : Finset (Fin k)).filter (fun j => cls j = I) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _ heq
          have hvj : v ∈ cls j := heq.symm ▸ hvI
          have hcj : c v = j := (Finset.mem_filter.mp hvj).2
          exact hne (by rw [← heq, hcj])
        rw [hemp, Finset.card_empty]; norm_num
      · simp [hvI]
    · intro hnot; exact absurd (hcls_mem (c v)) hnot
  have hwt : fracColorWeight G y = (k : ℝ) := by
    unfold fracColorWeight
    have hnat : ∑ I ∈ indepSets G,
        ((Finset.univ : Finset (Fin k)).filter (fun j => cls j = I)).card = k := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := cls) (s := Finset.univ)
        (t := indepSets G) (fun j _ => hcls_mem j)
      simpa [Fintype.card_fin] using hfib.symm
    have hcast : ∑ I ∈ indepSets G, y I =
        ((∑ I ∈ indepSets G,
          ((Finset.univ : Finset (Fin k)).filter (fun j => cls j = I)).card : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hnat]
  refine ⟨y, ⟨?_, ?_, ?_⟩, hwt, hcov⟩
  · intro I; simp only [y]; positivity
  · intro I hnot
    simp only [y]
    have hemp : (Finset.univ : Finset (Fin k)).filter (fun j => cls j = I) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ heq
      exact hnot (heq ▸ colorClass_isIndepSet c j)
    rw [hemp, Finset.card_empty]; norm_num
  · intro v; rw [hcov v]

/-- **Theorem 2 (Weak LP Duality for Fractional Colourings).**
For every finite simple graph `G`, every fractional colouring `y`, and every fractional
dual-price weight `w`, `∑_v w(v) ≤ ∑_{I ∈ ℐ(G)} y(I)`. -/
theorem weak_lp_duality_fracColoring {n : ℕ} (G : SimpleGraph (Fin n))
    {y : Finset (Fin n) → ℝ} {w : Fin n → ℝ}
    (hy : IsFracColoring G y) (hw : IsFracDualPrice G w) :
    dualPriceSum w ≤ fracColorWeight G y := by
  calc dualPriceSum w
      = ∑ v : Fin n, w v * 1 := by simp [dualPriceSum]
    _ ≤ ∑ v : Fin n, w v * (∑ I ∈ indepSets G, if v ∈ I then y I else 0) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hy.2.2 v) (hw.1 v)
    _ = ∑ v : Fin n, ∑ I ∈ indepSets G, (if v ∈ I then w v * y I else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
    _ = ∑ I ∈ indepSets G, ∑ v : Fin n, (if v ∈ I then w v * y I else 0) := Finset.sum_comm
    _ = ∑ I ∈ indepSets G, (∑ v ∈ I, w v) * y I := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_filter, Finset.sum_mul]
        have hfilt : Finset.univ.filter (fun v : Fin n => v ∈ I) = I := by ext v; simp
        rw [hfilt]
    _ ≤ ∑ I ∈ indepSets G, 1 * y I :=
        Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_right (hw.2 I hI) (hy.1 I)
    _ = fracColorWeight G y := by simp [fracColorWeight]

/-- **Theorem 3 (Dual-Price Lower Bound on `χ_f(G)`).**
For every fractional dual-price weight `w`, `∑_v w(v) ≤ χ_f(G)`. -/
theorem dualPrice_le_fracChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n))
    {w : Fin n → ℝ} (hw : IsFracDualPrice G w) :
    dualPriceSum w ≤ fracChromaticNumber G := by
  refine le_csInf (fracColorWeight_set_nonempty G) ?_
  rintro t ⟨y, hy, rfl⟩
  exact weak_lp_duality_fracColoring G hy hw

/-- **Theorem 4 (Fractional Chromatic Number Upper-Bounded by `χ(G)`).**
For every finite graph `G : SimpleGraph (Fin n)`, `χ_f(G) ≤ χ(G)`. -/
theorem fracChromaticNumber_le_chromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) :
    fracChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨c⟩ := exists_optimal_coloring G
  obtain ⟨y, hy, hwt, _⟩ := proper_coloring_gives_fracColoring G c
  exact csInf_le (fracColorWeight_set_bddBelow G) ⟨y, hy, hwt⟩

/-- **Theorem 5 (Dual-Price & Fractional Ceiling Lower Bounds on `χ(G)`).**
For every fractional dual-price weight `w`, `∑_v w(v) ≤ χ_f(G) ≤ χ(G)` and
`⌈∑_v w(v)⌉₊ ≤ χ(G)` as well as `⌈χ_f(G)⌉₊ ≤ χ(G)`. -/
theorem ceil_dualPrice_le_chromaticNumber {n : ℕ} (G : SimpleGraph (Fin n))
    {w : Fin n → ℝ} (hw : IsFracDualPrice G w) :
    dualPriceSum w ≤ fracChromaticNumber G ∧
    fracChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ) ∧
    (Nat.ceil (dualPriceSum w) : ℕ∞) ≤ G.chromaticNumber ∧
    (Nat.ceil (fracChromaticNumber G) : ℕ∞) ≤ G.chromaticNumber := by
  have h1 := dualPrice_le_fracChromaticNumber G hw
  have h2 := fracChromaticNumber_le_chromaticNumber G
  have hceil2 : Nat.ceil (fracChromaticNumber G) ≤ G.chromaticNumber.toNat :=
    Nat.ceil_le.mpr h2
  have hceil1 : Nat.ceil (dualPriceSum w) ≤ G.chromaticNumber.toNat :=
    Nat.ceil_le.mpr (le_trans h1 h2)
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [chromaticNumber_eq_toNat_fin G]; exact_mod_cast hceil1
  · rw [chromaticNumber_eq_toNat_fin G]; exact_mod_cast hceil2

/-- **Theorem 6 (Uniform Dual-Price Independence Bound `n / a ≤ χ_f(G)` and `⌈n / a⌉ ≤ χ(G)`).**
If `α(G) ≤ a` (`a ≥ 1`), then `w(v) = 1 / a` is a valid dual price, giving
`n / a ≤ χ_f(G)` and `⌈n / a⌉ ≤ χ(G)`. -/
theorem uniform_dualPrice_alpha_bound {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 1 ≤ a) (hα : indepNumBounded G a) :
    (n : ℝ) / (a : ℝ) ≤ fracChromaticNumber G ∧
    (((n + a - 1) / a : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  let w : Fin n → ℝ := fun _ => 1 / (a : ℝ)
  have hw : IsFracDualPrice G w := by
    refine ⟨fun _ => by positivity, fun I hI => ?_⟩
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [div_le_one ha_pos]
    exact_mod_cast hα I hI
  have hsum : dualPriceSum w = (n : ℝ) / (a : ℝ) := by
    unfold dualPriceSum
    simp [w, div_eq_mul_inv]
  have hchain := ceil_dualPrice_le_chromaticNumber G hw
  rw [hsum] at hchain
  refine ⟨hchain.1, ?_⟩
  rw [← nat_ceil_div_eq n a ha]
  exact hchain.2.2.1

/-! ## Section 3: Saturated-Phase LP Lower Bound, Berge-Acyclic Integrality, and Exact Round-Up -/

private noncomputable def trimStep {n : ℕ} (G : SimpleGraph (Fin n))
    (y : Finset (Fin n) → ℝ) (v : Fin n) : Finset (Fin n) → ℝ :=
  let L := ∑ I ∈ indepSets G, if v ∈ I then y I else 0
  fun J =>
    if v ∈ J then y J / L
    else y J + (1 - 1 / L) * y (insert v J)

private lemma sum_indepSets_eq_sum_univ {n : ℕ} (G : SimpleGraph (Fin n))
    {f : Finset (Fin n) → ℝ} (hzero : ∀ I, ¬ isIndepSet G I → f I = 0) :
    ∑ I ∈ indepSets G, f I = ∑ I : Finset (Fin n), f I := by
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro I _ hnot
  exact hzero I (by simpa [mem_indepSets_iff] using hnot)

private lemma trimStep_preserves {n : ℕ} (G : SimpleGraph (Fin n))
    {y : Finset (Fin n) → ℝ} (hy : IsFracColoring G y) (v : Fin n) :
    let y' := trimStep G y v
    IsFracColoring G y' ∧
    fracColorWeight G y' = fracColorWeight G y ∧
    (∑ I ∈ indepSets G, if v ∈ I then y' I else 0) = 1 ∧
    ∀ u : Fin n, u ≠ v →
      (∑ I ∈ indepSets G, if u ∈ I then y' I else 0) =
      (∑ I ∈ indepSets G, if u ∈ I then y I else 0) := by
  dsimp only
  set L := ∑ I ∈ indepSets G, if v ∈ I then y I else 0
  have hL1 : 1 ≤ L := hy.2.2 v
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have h1mL : 0 ≤ 1 - 1 / L := by
    have : 1 / L ≤ 1 := (div_le_one hLpos).mpr hL1
    linarith
  have hsupp_ins : ∀ J, ¬ isIndepSet G J → y (insert v J) = 0 := fun J hnot =>
    hy.2.1 (insert v J) (fun hind => hnot (isIndepSet_subset (Finset.subset_insert v J) hind))
  have hnonneg : ∀ J, 0 ≤ trimStep G y v J := by
    intro J
    simp only [trimStep]
    split_ifs
    · exact div_nonneg (hy.1 J) (le_of_lt hLpos)
    · have := mul_nonneg h1mL (hy.1 (insert v J))
      linarith [hy.1 J]
  have hzero : ∀ J, ¬ isIndepSet G J → trimStep G y v J = 0 := by
    intro J hnot
    simp only [trimStep]
    split_ifs
    · rw [hy.2.1 J hnot, zero_div]
    · rw [hy.2.1 J hnot, hsupp_ins J hnot, mul_zero, add_zero]
  have hbij_univ : ∀ (P : Finset (Fin n) → Prop),
      (∀ J, v ∉ J → (P (insert v J) ↔ P J)) →
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J => v ∉ J ∧ P J),
        y (insert v J) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I => v ∈ I ∧ P I), y I := by
    intro P hP
    refine Finset.sum_bij (fun J _ => insert v J) ?_ ?_ ?_ ?_
    · intro J hJ
      rcases Finset.mem_filter.mp hJ with ⟨_, hvnot, hPJ⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_insert_self v J, (hP J hvnot).mpr hPJ⟩
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have hv₁ : v ∉ J₁ := (Finset.mem_filter.mp hJ₁).2.1
      have hv₂ : v ∉ J₂ := (Finset.mem_filter.mp hJ₂).2.1
      have := congrArg (fun S => S.erase v) heq
      simpa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using this
    · intro I hI
      rcases Finset.mem_filter.mp hI with ⟨_, hvI, hPI⟩
      refine ⟨I.erase v, ?_, Finset.insert_erase hvI⟩
      have hvnot : v ∉ I.erase v := Finset.notMem_erase v I
      have hPer : P (I.erase v) := (hP (I.erase v) hvnot).mp (by rwa [Finset.insert_erase hvI])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnot, hPer⟩
    · intro _ _; rfl
  have hload_v : (∑ I ∈ indepSets G, if v ∈ I then trimStep G y v I else 0) = 1 := by
    have hrew : ∑ I ∈ indepSets G, (if v ∈ I then trimStep G y v I else 0) =
        (∑ I ∈ indepSets G, if v ∈ I then y I else 0) / L := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hvI : v ∈ I
      · simp [trimStep, hvI, L]
      · simp [hvI]
    rw [hrew]
    exact div_self hLne
  have hload_u : ∀ u : Fin n, u ≠ v →
      (∑ I ∈ indepSets G, if u ∈ I then trimStep G y v I else 0) =
      (∑ I ∈ indepSets G, if u ∈ I then y I else 0) := by
    intro u huv
    have h1 := sum_indepSets_eq_sum_univ G (f := fun I => if u ∈ I then trimStep G y v I else 0)
      (fun I hnot => by simp [hzero I hnot])
    have h2 := sum_indepSets_eq_sum_univ G (f := fun I => if u ∈ I then y I else 0)
      (fun I hnot => by simp [hy.2.1 I hnot])
    rw [h1, h2]
    let S₁ := (Finset.univ : Finset (Finset (Fin n))).filter (fun I => v ∈ I ∧ u ∈ I)
    let S₂ := (Finset.univ : Finset (Finset (Fin n))).filter (fun I => v ∉ I ∧ u ∈ I)
    have hsplit : ∀ f : Finset (Fin n) → ℝ,
        (∑ I : Finset (Fin n), if u ∈ I then f I else 0) =
        (∑ I ∈ S₁, f I) + (∑ I ∈ S₂, f I) := by
      intro f
      rw [← Finset.sum_filter]
      have hunion : (Finset.univ : Finset (Finset (Fin n))).filter (fun I => u ∈ I) = S₁ ∪ S₂ := by
        ext I; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro I hI₁ hI₂
        exact (Finset.mem_filter.mp hI₂).2.1 (Finset.mem_filter.mp hI₁).2.1
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit (trimStep G y v), hsplit y]
    have hS₁ : ∑ I ∈ S₁, trimStep G y v I = (∑ I ∈ S₁, y I) / L := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hvI : v ∈ I := (Finset.mem_filter.mp hI).2.1
      simp [trimStep, hvI, L]
    have hS₂ : ∑ J ∈ S₂, trimStep G y v J =
        (∑ J ∈ S₂, y J) + (1 - 1 / L) * (∑ I ∈ S₁, y I) := by
      have hcongr : ∑ J ∈ S₂, trimStep G y v J =
          ∑ J ∈ S₂, (y J + (1 - 1 / L) * y (insert v J)) := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hvnot : v ∉ J := (Finset.mem_filter.mp hJ).2.1
        simp [trimStep, hvnot, L]
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      have hbij := hbij_univ (fun I => u ∈ I) (fun J _ => by simp [Finset.mem_insert, huv])
      convert hbij using 2 <;> (ext I; simp [S₁, S₂])
    rw [hS₁, hS₂]
    field_simp [hLne]
    ring
  have hwt : fracColorWeight G (trimStep G y v) = fracColorWeight G y := by
    unfold fracColorWeight
    rw [sum_indepSets_eq_sum_univ G hzero, sum_indepSets_eq_sum_univ G hy.2.1]
    let S₁ := (Finset.univ : Finset (Finset (Fin n))).filter (fun I => v ∈ I ∧ True)
    let S₂ := (Finset.univ : Finset (Finset (Fin n))).filter (fun I => v ∉ I ∧ True)
    have hsplit : ∀ f : Finset (Fin n) → ℝ,
        (∑ I : Finset (Fin n), f I) = (∑ I ∈ S₁, f I) + (∑ I ∈ S₂, f I) := by
      intro f
      have hunion : (Finset.univ : Finset (Finset (Fin n))) = S₁ ∪ S₂ := by
        ext I; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro I hI₁ hI₂
        exact (Finset.mem_filter.mp hI₂).2.1 (Finset.mem_filter.mp hI₁).2.1
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    rw [hsplit (trimStep G y v), hsplit y]
    have hS₁ : ∑ I ∈ S₁, trimStep G y v I = (∑ I ∈ S₁, y I) / L := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hvI : v ∈ I := (Finset.mem_filter.mp hI).2.1
      simp [trimStep, hvI, L]
    have hS₂ : ∑ J ∈ S₂, trimStep G y v J =
        (∑ J ∈ S₂, y J) + (1 - 1 / L) * (∑ I ∈ S₁, y I) := by
      have hcongr : ∑ J ∈ S₂, trimStep G y v J =
          ∑ J ∈ S₂, (y J + (1 - 1 / L) * y (insert v J)) := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hvnot : v ∉ J := (Finset.mem_filter.mp hJ).2.1
        simp [trimStep, hvnot, L]
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      convert hbij_univ (fun _ => True) (fun _ _ => Iff.rfl) using 2 <;> (ext I; simp [S₁, S₂])
    rw [hS₁, hS₂]
    field_simp [hLne]
    ring
  refine ⟨⟨hnonneg, hzero, ?_⟩, hwt, hload_v, hload_u⟩
  intro u
  by_cases huv : u = v
  · subst huv; rw [hload_v]
  · rw [hload_u u huv]; exact hy.2.2 u

/-- **Theorem 7 (Weight-Preserving Tight Fractional-Colouring Trimming; Paper II Prop. `cor:v7-sat-roundup`, Step 1).**
Every fractional colouring `y` of a finite graph `G` can be trimmed to a fractional colouring `y'`
of the EXACT same total weight `∑_I y'(I) = ∑_I y(I)` such that every vertex `v ∈ Fin n` has exact
unit load `∑_{I ∋ v} y'(I) = 1`. -/
theorem fracColoring_trim_tight {n : ℕ} (G : SimpleGraph (Fin n))
    {y : Finset (Fin n) → ℝ} (hy : IsFracColoring G y) :
    ∃ y' : Finset (Fin n) → ℝ,
      IsFracColoring G y' ∧
      fracColorWeight G y' = fracColorWeight G y ∧
      ∀ v : Fin n, (∑ I ∈ indepSets G, if v ∈ I then y' I else 0) = 1 := by
  have hind : ∀ S : Finset (Fin n),
      ∃ y' : Finset (Fin n) → ℝ,
        IsFracColoring G y' ∧
        fracColorWeight G y' = fracColorWeight G y ∧
        ∀ v ∈ S, (∑ I ∈ indepSets G, if v ∈ I then y' I else 0) = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨y, hy, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert v S hv ih =>
      rcases ih with ⟨y₁, hy₁, hwt₁, htight₁⟩
      obtain ⟨hy₂, hwt₂, hv₂, hu₂⟩ := trimStep_preserves G hy₁ v
      refine ⟨trimStep G y₁ v, hy₂, hwt₂.trans hwt₁, ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact hv₂
      · have huv : u ≠ v := fun h => hv (h ▸ huS)
        rw [hu₂ u huv]
        exact htight₁ u huS
  obtain ⟨y', hy', hwt', htight'⟩ := hind Finset.univ
  exact ⟨y', hy', hwt', fun v => htight' v (Finset.mem_univ v)⟩

/-- **Theorem 8 (Saturated-Phase Fractional LP Lower Bound; Paper II Prop. `cor:v7-sat-roundup`, Step 1).**
For every finite graph `G : SimpleGraph (Fin n)` with `α(G) ≤ a` (`a ≥ 2`),
`(n - ν_a^*(G)) / (a - 1) ≤ χ_f(G)`. -/
theorem fracChromatic_saturated_lp_lower_bound {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 2 ≤ a) (hα : indepNumBounded G a) :
    ((n : ℝ) - fracPackNum G a) / ((a - 1 : ℕ) : ℝ) ≤ fracChromaticNumber G := by
  have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by
    have : 1 ≤ a - 1 := by omega
    exact_mod_cast this
  have hne_a : ∀ e ∈ indepSetsOfSize G a, e.Nonempty := by
    intro e he
    have hcard : e.card = a := (mem_indepSetsOfSize_iff.mp he).2
    exact Finset.card_pos.mp (by omega)
  refine le_csInf (fracColorWeight_set_nonempty G) ?_
  rintro t ⟨y, hy, rfl⟩
  obtain ⟨y', hy', hwt', htight'⟩ := fracColoring_trim_tight G hy
  rw [← hwt']
  let z : Finset (Fin n) → ℝ := fun I => if I ∈ indepSetsOfSize G a then y' I else 0
  have hz : IsHyperFracPacking (indepSetsOfSize G a) z := by
    refine ⟨fun I => by simp only [z]; split_ifs; exact hy'.1 I; exact le_rfl,
      fun I hnot => by simp [z, hnot], fun v => ?_⟩
    calc ∑ I ∈ indepSetsOfSize G a, (if v ∈ I then z I else 0)
        = ∑ I ∈ indepSetsOfSize G a, (if v ∈ I then y' I else 0) :=
          Finset.sum_congr rfl fun I hI => by simp [z, hI]
      _ ≤ ∑ I ∈ indepSets G, (if v ∈ I then y' I else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun I _ _ => by split_ifs; exact hy'.1 I; exact le_rfl)
      _ = 1 := htight' v
  have hpack_le : ∑ I ∈ indepSetsOfSize G a, y' I ≤ fracPackNum G a := by
    have hzw : hyperFracPackWeight (indepSetsOfSize G a) z = ∑ I ∈ indepSetsOfSize G a, y' I := by
      unfold hyperFracPackWeight
      refine Finset.sum_congr rfl fun I hI => by simp [z, hI]
    rw [← hzw]
    exact le_csSup (hyperFracPackWeight_set_bddAbove hne_a) ⟨z, hz, rfl⟩
  have hn_eq : (n : ℝ) = ∑ I ∈ indepSets G, (I.card : ℝ) * y' I := by
    calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
      _ = ∑ v : Fin n, ∑ I ∈ indepSets G, (if v ∈ I then y' I else 0) :=
          Finset.sum_congr rfl fun v _ => (htight' v).symm
      _ = ∑ I ∈ indepSets G, ∑ v : Fin n, (if v ∈ I then y' I else 0) := Finset.sum_comm
      _ = ∑ I ∈ indepSets G, (I.card : ℝ) * y' I := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : Finset.univ.filter (fun v : Fin n => v ∈ I) = I := by ext v; simp
          rw [hfilt]
  have hn_le : (n : ℝ) ≤ ((a - 1 : ℕ) : ℝ) * fracColorWeight G y' +
      ∑ I ∈ indepSetsOfSize G a, y' I := by
    rw [hn_eq, fracColorWeight, Finset.mul_sum]
    have hsub_a : indepSetsOfSize G a ⊆ indepSets G := Finset.filter_subset _ _
    have hsplit : ∑ I ∈ indepSets G, (I.card : ℝ) * y' I =
        ∑ I ∈ indepSetsOfSize G a, (I.card : ℝ) * y' I +
        ∑ I ∈ indepSets G \ indepSetsOfSize G a, (I.card : ℝ) * y' I := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_a]
    have hsplit2 : ∑ I ∈ indepSets G, ((a - 1 : ℕ) : ℝ) * y' I =
        ∑ I ∈ indepSetsOfSize G a, ((a - 1 : ℕ) : ℝ) * y' I +
        ∑ I ∈ indepSets G \ indepSetsOfSize G a, ((a - 1 : ℕ) : ℝ) * y' I := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_a]
    rw [hsplit, hsplit2]
    have hA : ∑ I ∈ indepSetsOfSize G a, (I.card : ℝ) * y' I =
        ∑ I ∈ indepSetsOfSize G a, ((a - 1 : ℕ) : ℝ) * y' I +
        ∑ I ∈ indepSetsOfSize G a, y' I := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hcard : I.card = a := (mem_indepSetsOfSize_iff.mp hI).2
      have ha_real : (a : ℝ) = ((a - 1 : ℕ) : ℝ) + 1 := by
        have : a = (a - 1) + 1 := by omega
        exact_mod_cast this
      rw [hcard, ha_real]; ring
    have hB : ∑ I ∈ indepSets G \ indepSetsOfSize G a, (I.card : ℝ) * y' I ≤
        ∑ I ∈ indepSets G \ indepSetsOfSize G a, ((a - 1 : ℕ) : ℝ) * y' I := by
      refine Finset.sum_le_sum fun I hI => ?_
      rcases Finset.mem_sdiff.mp hI with ⟨hIind, hInot⟩
      have hle : I.card ≤ a := hα I hIind
      have hne : I.card ≠ a := fun heq => hInot (Finset.mem_filter.mpr ⟨hIind, heq⟩)
      have hle1 : (I.card : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show I.card ≤ a - 1 by omega)
      exact mul_le_mul_of_nonneg_right hle1 (hy'.1 I)
    linarith
  rw [div_le_iff₀ ha1_pos]
  linarith

/-! ### Berge-Acyclic Hypergraph Matching Integrality (`ν^*(ℋ) = ν(ℋ)`) -/

private lemma incidenceGraph_isAcyclic_of_subset {n : ℕ}
    {ℋ' ℋ : Finset (Finset (Fin n))} (hsub : ℋ' ⊆ ℋ) (hacyc : IsBergeAcyclic ℋ) :
    IsBergeAcyclic ℋ' := by
  let f : (incidenceGraph ℋ') →g (incidenceGraph ℋ) :=
    { toFun := fun x => match x with
        | Sum.inl v => Sum.inl v
        | Sum.inr e => Sum.inr ⟨e.1, hsub e.2⟩
      map_rel' := by
        intro x y h
        cases x <;> cases y <;> exact h }
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr (Subtype.ext (congrArg Subtype.val h))
  intro v c hc
  exact hacyc (c.map f) (hc.map hinj)

private lemma berge_acyclic_exists_simplicial_edge {n : ℕ}
    {ℋ : Finset (Finset (Fin n))} (hacyc : IsBergeAcyclic ℋ) (hne : ℋ.Nonempty) :
    ∃ e ∈ ℋ,
      (e.filter (fun v => 2 ≤ (ℋ.filter (fun f => v ∈ f)).card)).card ≤ 1 := by
  let V₂ : Finset (Fin n) := Finset.univ.filter (fun v => 2 ≤ (ℋ.filter (fun f => v ∈ f)).card)
  let S : Set (Fin n ⊕ { e : Finset (Fin n) // e ∈ ℋ }) :=
    { x | match x with | Sum.inl v => v ∈ V₂ | Sum.inr _ => True }
  let B' := (incidenceGraph ℋ).induce S
  have hB'_acyc : B'.IsAcyclic := by
    intro x c hc
    exact hacyc (c.map (SimpleGraph.Embedding.induce (G := incidenceGraph ℋ) S).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := incidenceGraph ℋ) S).injective)
  have hne_S : Nonempty S := by
    obtain ⟨e₀, he₀⟩ := hne
    exact ⟨⟨Sum.inr ⟨e₀, he₀⟩, trivial⟩⟩
  have hcard_ineq := hB'_acyc.ncard_edgeSet_add_one_le_card
  have hncard_edges : B'.edgeSet.ncard = B'.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hnat_card : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
  rw [hncard_edges, hnat_card] at hcard_ineq
  have hhand := B'.sum_degrees_eq_twice_card_edges
  have hsum_lt : ∑ x : S, B'.degree x < 2 * Fintype.card S := by omega
  let eS : S ≃ ({ v : Fin n // v ∈ V₂ } ⊕ { e : Finset (Fin n) // e ∈ ℋ }) :=
    { toFun := fun x => match x with
        | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v, hv⟩
        | ⟨Sum.inr e, _⟩ => Sum.inr e
      invFun := fun y => match y with
        | Sum.inl ⟨v, hv⟩ => ⟨Sum.inl v, hv⟩
        | Sum.inr e => ⟨Sum.inr e, trivial⟩
      left_inv := fun x => by rcases x with ⟨v | e, h⟩ <;> rfl
      right_inv := fun y => by rcases y with ⟨v, hv⟩ | e <;> rfl }
  have hcard_S : Fintype.card S = V₂.card + ℋ.card := by
    rw [Fintype.card_congr eS, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hsum_split : ∑ x : S, B'.degree x =
      (∑ v : { v : Fin n // v ∈ V₂ }, B'.degree ⟨Sum.inl v.1, v.2⟩) +
      (∑ e : { e : Finset (Fin n) // e ∈ ℋ }, B'.degree ⟨Sum.inr e, trivial⟩) := by
    have h1 : ∑ x : S, B'.degree x =
        ∑ y : ({ v : Fin n // v ∈ V₂ } ⊕ { e : Finset (Fin n) // e ∈ ℋ }),
          B'.degree (eS.symm y) :=
      Fintype.sum_equiv eS _ _ (fun x => by
        rcases x with ⟨v | e, hx⟩ <;> rfl)
    rw [h1, Fintype.sum_sum_type]
    rfl
  have hdeg_V₂ : ∀ v : { v : Fin n // v ∈ V₂ }, 2 ≤ B'.degree ⟨Sum.inl v.1, v.2⟩ := by
    intro v
    have hv2 : 2 ≤ (ℋ.filter (fun f => v.1 ∈ f)).card := (Finset.mem_filter.mp v.2).2
    have hcard_eq : (ℋ.filter (fun f => v.1 ∈ f)).card =
        (B'.neighborFinset ⟨Sum.inl v.1, v.2⟩).card := by
      refine Finset.card_bij
        (fun f hf => ⟨Sum.inr ⟨f, (Finset.mem_filter.mp hf).1⟩, trivial⟩) ?_ ?_ ?_
      · intro f hf
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hf).2
      · intro f₁ _ f₂ _ heq
        have h1 : (Sum.inr ⟨f₁, _⟩ : Fin n ⊕ { e // e ∈ ℋ }) = Sum.inr ⟨f₂, _⟩ :=
          congrArg Subtype.val heq
        exact congrArg Subtype.val (Sum.inr.inj h1)
      · intro x hx
        have hadj : B'.Adj ⟨Sum.inl v.1, v.2⟩ x := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
        rcases x with ⟨w | e, hxS⟩
        · exact False.elim hadj
        · exact ⟨e.1, Finset.mem_filter.mpr ⟨e.2, hadj⟩, rfl⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_eq
    omega
  have hsum_V₂ : 2 * V₂.card ≤ ∑ v : { v : Fin n // v ∈ V₂ }, B'.degree ⟨Sum.inl v.1, v.2⟩ := by
    calc 2 * V₂.card = ∑ _v : { v : Fin n // v ∈ V₂ }, 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v : { v : Fin n // v ∈ V₂ }, B'.degree ⟨Sum.inl v.1, v.2⟩ :=
          Finset.sum_le_sum fun v _ => hdeg_V₂ v
  have hsum_E_lt : ∑ e : { e : Finset (Fin n) // e ∈ ℋ }, B'.degree ⟨Sum.inr e, trivial⟩ <
      2 * ℋ.card := by omega
  have hex_e : ∃ e : { e : Finset (Fin n) // e ∈ ℋ }, B'.degree ⟨Sum.inr e, trivial⟩ ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : 2 * ℋ.card ≤
        ∑ e : { e : Finset (Fin n) // e ∈ ℋ }, B'.degree ⟨Sum.inr e, trivial⟩ := by
      calc 2 * ℋ.card = ∑ _e : { e : Finset (Fin n) // e ∈ ℋ }, 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ e : { e : Finset (Fin n) // e ∈ ℋ }, B'.degree ⟨Sum.inr e, trivial⟩ :=
            Finset.sum_le_sum fun e _ => hall e
    omega
  obtain ⟨⟨e, heH⟩, hdeg_le⟩ := hex_e
  have hcard_eq : (e.filter (fun v => 2 ≤ (ℋ.filter (fun f => v ∈ f)).card)).card =
      (B'.neighborFinset ⟨Sum.inr ⟨e, heH⟩, trivial⟩).card := by
    refine Finset.card_bij
      (fun v hv => ⟨Sum.inl v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩⟩)
      ?_ ?_ ?_
    · intro v hv
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).1
    · intro v₁ _ v₂ _ heq
      exact Sum.inl.inj (congrArg Subtype.val heq)
    · intro x hx
      have hadj : B'.Adj ⟨Sum.inr ⟨e, heH⟩, trivial⟩ x :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hx
      rcases x with ⟨v | f, hxS⟩
      · have hv2 : 2 ≤ (ℋ.filter (fun g => v ∈ g)).card :=
          (Finset.mem_filter.mp (show v ∈ V₂ from hxS)).2
        exact ⟨v, Finset.mem_filter.mpr ⟨hadj, hv2⟩, rfl⟩
      · exact False.elim hadj
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_eq
  exact ⟨e, heH, by omega⟩

/-- **Theorem 9 (Berge-Acyclic Hypergraph Matching Integrality; Paper II Prop. `cor:v7-sat-roundup`, Step 2).**
If `ℋ` is a finite hypergraph of nonempty subsets of `Fin n` whose vertex–hyperedge bipartite
incidence graph `B(ℋ)` is acyclic (a forest), then its fractional packing number equals its
exact integer packing number: `ν^*(ℋ) = ν(ℋ)`. -/
theorem berge_acyclic_fracPack_eq_pack {n : ℕ} (ℋ : Finset (Finset (Fin n)))
    (hne : ∀ e ∈ ℋ, e.Nonempty) (hacyc : IsBergeAcyclic ℋ) :
    hyperFracPackNum ℋ = (hyperPackNum ℋ : ℝ) := by
  suffices hmain : ∀ k : ℕ, ∀ ℋ : Finset (Finset (Fin n)),
      ℋ.card ≤ k → (∀ e ∈ ℋ, e.Nonempty) → IsBergeAcyclic ℋ →
      hyperFracPackNum ℋ = (hyperPackNum ℋ : ℝ) from
    hmain ℋ.card ℋ le_rfl hne hacyc
  intro k
  induction k with
  | zero =>
    intro ℋ hcard _ _
    have hemp : ℋ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hemp
    have hpack0 : hyperPackNum (∅ : Finset (Finset (Fin n))) = 0 := by
      unfold hyperPackNum
      have hfilt : ((∅ : Finset (Finset (Fin n))).powerset.filter isDisjointFamily) = {∅} := by
        ext M
        simp only [Finset.mem_filter, Finset.powerset_empty, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
      rw [hfilt]; simp
    have hfrac0 : hyperFracPackNum (∅ : Finset (Finset (Fin n))) = 0 := by
      unfold hyperFracPackNum
      have hset : { t : ℝ | ∃ z, IsHyperFracPacking (∅ : Finset (Finset (Fin n))) z ∧
          hyperFracPackWeight ∅ z = t } = {0} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨z, _, rfl⟩; simp [hyperFracPackWeight]
        · rintro rfl
          exact ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩,
            by simp [hyperFracPackWeight]⟩
      rw [hset, csSup_singleton]
    rw [hfrac0, hpack0]; norm_num
  | succ k ih =>
    intro ℋ hcard hne hacyc
    by_cases hemp : ℋ = ∅
    · exact ih ℋ (by simp [hemp]) hne hacyc
    have hnon : ℋ.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
    obtain ⟨e, heH, hsim⟩ := berge_acyclic_exists_simplicial_edge hacyc hnon
    let S_high := e.filter (fun v => 2 ≤ (ℋ.filter (fun f => v ∈ f)).card)
    have hle_pack : hyperFracPackNum ℋ ≤ (hyperPackNum ℋ : ℝ) := by
      by_cases hS : S_high = ∅
      · -- Case 1: `e` is isolated (disjoint from all other `f ∈ ℋ \ {e}`)
        have he_disj : ∀ f ∈ ℋ.erase e, Disjoint e f := by
          intro f hf
          rcases Finset.mem_erase.mp hf with ⟨hfe, hfH⟩
          rw [Finset.disjoint_left]
          intro v hve hvf
          have hpair : ({e, f} : Finset (Finset (Fin n))) ⊆ ℋ.filter (fun g => v ∈ g) := by
            intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg'
            · exact Finset.mem_filter.mpr ⟨heH, hve⟩
            · rw [Finset.mem_singleton.mp hg']
              exact Finset.mem_filter.mpr ⟨hfH, hvf⟩
          have h2 : 2 ≤ (ℋ.filter (fun g => v ∈ g)).card := by
            calc 2 = ({e, f} : Finset (Finset (Fin n))).card :=
                  (Finset.card_pair hfe.symm).symm
              _ ≤ (ℋ.filter (fun g => v ∈ g)).card := Finset.card_le_card hpair
          have hvS : v ∈ S_high := Finset.mem_filter.mpr ⟨hve, h2⟩
          rw [hS] at hvS
          exact Finset.notMem_empty v hvS
        let ℋ' := ℋ.erase e
        have hsub : ℋ' ⊆ ℋ := Finset.erase_subset e ℋ
        have hcard' : ℋ'.card ≤ k := by
          have h1 := Finset.card_erase_of_mem heH
          change (ℋ.erase e).card ≤ k
          omega
        have hih' : hyperFracPackNum ℋ' = (hyperPackNum ℋ' : ℝ) :=
          ih ℋ' hcard' (fun f hf => hne f (hsub hf))
            (incidenceGraph_isAcyclic_of_subset hsub hacyc)
        have hpack_ge : hyperPackNum ℋ' + 1 ≤ hyperPackNum ℋ := by
          obtain ⟨M', hM'sub, hM'disj, hM'card⟩ := exists_max_hyperPack ℋ'
          have he_notM' : e ∉ M' := fun hm => (Finset.notMem_erase e ℋ) (hM'sub hm)
          have hdisj_ins : isDisjointFamily (insert e M') := by
            intro A hA B hB hAB
            rcases Finset.mem_insert.mp hA with rfl | hAM <;>
              rcases Finset.mem_insert.mp hB with rfl | hBM
            · exact absurd rfl hAB
            · exact he_disj B (hM'sub hBM)
            · exact (he_disj A (hM'sub hAM)).symm
            · exact hM'disj A hAM B hBM hAB
          have hsub_ins : insert e M' ⊆ ℋ :=
            Finset.insert_subset_iff.mpr ⟨heH, hM'sub.trans hsub⟩
          have hge := hyperPackNum_ge_card hsub_ins hdisj_ins
          rw [Finset.card_insert_of_notMem he_notM', hM'card] at hge
          exact hge
        refine csSup_le (hyperFracPackWeight_set_nonempty ℋ) ?_
        rintro t ⟨z, hz, rfl⟩
        obtain ⟨v₀, hv₀e⟩ := hne e heH
        have hze_le : z e ≤ 1 := by
          have hsingle := Finset.single_le_sum
            (f := fun I => if v₀ ∈ I then z I else 0)
            (fun I _ => by split_ifs; exact hz.1 I; exact le_rfl) heH
          simp only [hv₀e, ↓reduceIte] at hsingle
          exact le_trans hsingle (hz.2.2 v₀)
        let z' : Finset (Fin n) → ℝ := fun I => if I ∈ ℋ' then z I else 0
        have hz' : IsHyperFracPacking ℋ' z' := by
          refine ⟨fun I => by simp only [z']; split_ifs; exact hz.1 I; exact le_rfl,
            fun I hnot => by simp [z', hnot], fun v => ?_⟩
          calc ∑ I ∈ ℋ', (if v ∈ I then z' I else 0)
              = ∑ I ∈ ℋ', (if v ∈ I then z I else 0) :=
                Finset.sum_congr rfl fun I hI => by simp [z', hI]
            _ ≤ ∑ I ∈ ℋ, (if v ∈ I then z I else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun I _ _ => by split_ifs; exact hz.1 I; exact le_rfl)
            _ ≤ 1 := hz.2.2 v
        have hsum' : ∑ I ∈ ℋ', z I ≤ (hyperPackNum ℋ' : ℝ) := by
          have hzw' : hyperFracPackWeight ℋ' z' = ∑ I ∈ ℋ', z I :=
            Finset.sum_congr rfl fun I hI => by simp [z', hI]
          rw [← hih', ← hzw']
          exact le_csSup (hyperFracPackWeight_set_bddAbove (fun f hf => hne f (hsub hf)))
            ⟨z', hz', rfl⟩
        have hsplit : hyperFracPackWeight ℋ z = z e + ∑ I ∈ ℋ', z I := by
          unfold hyperFracPackWeight
          rw [← Finset.add_sum_erase ℋ z heH]
        have hcast : ((hyperPackNum ℋ' : ℝ) + 1) ≤ (hyperPackNum ℋ : ℝ) := by
          exact_mod_cast hpack_ge
        linarith
      · -- Case 2: `S_high` has a unique shared vertex `v₀`
        obtain ⟨v₀, hv₀S⟩ := Finset.ne_empty_iff_nonempty.mp hS
        have hS_eq : S_high = {v₀} := by
          have hcard1 : S_high.card = 1 :=
            le_antisymm hsim (Finset.card_pos.mpr ⟨v₀, hv₀S⟩)
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have hv₀w : v₀ = w := Finset.mem_singleton.mp (hw ▸ hv₀S)
          rw [hw, hv₀w]
        have hv₀e : v₀ ∈ e := (Finset.mem_filter.mp hv₀S).1
        let E_v := ℋ.filter (fun f => v₀ ∈ f)
        let ℋ' := ℋ \ E_v
        have hsub : ℋ' ⊆ ℋ := Finset.sdiff_subset
        have heEv : e ∈ E_v := Finset.mem_filter.mpr ⟨heH, hv₀e⟩
        have hcard' : ℋ'.card ≤ k := by
          have hsub_er : ℋ' ⊆ ℋ.erase e := by
            intro f hf
            rcases Finset.mem_sdiff.mp hf with ⟨hfH, hfnot⟩
            refine Finset.mem_erase.mpr ⟨fun hfe => hfnot (hfe ▸ heEv), hfH⟩
          have hle_er := Finset.card_le_card hsub_er
          have := Finset.card_erase_of_mem heH
          omega
        have he_disj' : ∀ f ∈ ℋ', Disjoint e f := by
          intro f hf
          rcases Finset.mem_sdiff.mp hf with ⟨hfH, hfnot⟩
          have hv₀notf : v₀ ∉ f := fun hv => hfnot (Finset.mem_filter.mpr ⟨hfH, hv⟩)
          have hfe : f ≠ e := fun h => hv₀notf (h ▸ hv₀e)
          rw [Finset.disjoint_left]
          intro v hve hvf
          have hpair : ({e, f} : Finset (Finset (Fin n))) ⊆ ℋ.filter (fun g => v ∈ g) := by
            intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg'
            · exact Finset.mem_filter.mpr ⟨heH, hve⟩
            · rw [Finset.mem_singleton.mp hg']
              exact Finset.mem_filter.mpr ⟨hfH, hvf⟩
          have h2 : 2 ≤ (ℋ.filter (fun g => v ∈ g)).card := by
            calc 2 = ({e, f} : Finset (Finset (Fin n))).card :=
                  (Finset.card_pair hfe.symm).symm
              _ ≤ (ℋ.filter (fun g => v ∈ g)).card := Finset.card_le_card hpair
          have hvS : v ∈ S_high := Finset.mem_filter.mpr ⟨hve, h2⟩
          rw [hS_eq, Finset.mem_singleton] at hvS
          exact hv₀notf (hvS ▸ hvf)
        have hih' : hyperFracPackNum ℋ' = (hyperPackNum ℋ' : ℝ) :=
          ih ℋ' hcard' (fun f hf => hne f (hsub hf))
            (incidenceGraph_isAcyclic_of_subset hsub hacyc)
        have hpack_ge : hyperPackNum ℋ' + 1 ≤ hyperPackNum ℋ := by
          obtain ⟨M', hM'sub, hM'disj, hM'card⟩ := exists_max_hyperPack ℋ'
          have he_notM' : e ∉ M' := fun hm => (Finset.mem_sdiff.mp (hM'sub hm)).2 heEv
          have hdisj_ins : isDisjointFamily (insert e M') := by
            intro A hA B hB hAB
            rcases Finset.mem_insert.mp hA with rfl | hAM <;>
              rcases Finset.mem_insert.mp hB with rfl | hBM
            · exact absurd rfl hAB
            · exact he_disj' B (hM'sub hBM)
            · exact (he_disj' A (hM'sub hAM)).symm
            · exact hM'disj A hAM B hBM hAB
          have hsub_ins : insert e M' ⊆ ℋ :=
            Finset.insert_subset_iff.mpr ⟨heH, hM'sub.trans hsub⟩
          have hge := hyperPackNum_ge_card hsub_ins hdisj_ins
          rw [Finset.card_insert_of_notMem he_notM', hM'card] at hge
          exact hge
        refine csSup_le (hyperFracPackWeight_set_nonempty ℋ) ?_
        rintro t ⟨z, hz, rfl⟩
        have hEv_le : ∑ I ∈ E_v, z I ≤ 1 := by
          have heq : ∑ I ∈ E_v, z I = ∑ I ∈ ℋ, (if v₀ ∈ I then z I else 0) := by
            rw [← Finset.sum_filter]
          rw [heq]
          exact hz.2.2 v₀
        let z' : Finset (Fin n) → ℝ := fun I => if I ∈ ℋ' then z I else 0
        have hz' : IsHyperFracPacking ℋ' z' := by
          refine ⟨fun I => by simp only [z']; split_ifs; exact hz.1 I; exact le_rfl,
            fun I hnot => by simp [z', hnot], fun v => ?_⟩
          calc ∑ I ∈ ℋ', (if v ∈ I then z' I else 0)
              = ∑ I ∈ ℋ', (if v ∈ I then z I else 0) :=
                Finset.sum_congr rfl fun I hI => by simp [z', hI]
            _ ≤ ∑ I ∈ ℋ, (if v ∈ I then z I else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun I _ _ => by split_ifs; exact hz.1 I; exact le_rfl)
            _ ≤ 1 := hz.2.2 v
        have hsum' : ∑ I ∈ ℋ', z I ≤ (hyperPackNum ℋ' : ℝ) := by
          have hzw' : hyperFracPackWeight ℋ' z' = ∑ I ∈ ℋ', z I :=
            Finset.sum_congr rfl fun I hI => by simp [z', hI]
          rw [← hih', ← hzw']
          exact le_csSup (hyperFracPackWeight_set_bddAbove (fun f hf => hne f (hsub hf)))
            ⟨z', hz', rfl⟩
        have hsplit : hyperFracPackWeight ℋ z = (∑ I ∈ E_v, z I) + (∑ I ∈ ℋ', z I) := by
          unfold hyperFracPackWeight
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        have hcast : ((hyperPackNum ℋ' : ℝ) + 1) ≤ (hyperPackNum ℋ : ℝ) := by
          exact_mod_cast hpack_ge
        linarith
    exact le_antisymm hle_pack (hyperPackNum_le_hyperFracPackNum hne)

/-- **Theorem 10 (Saturated-Phase Deterministic Packing-to-Colouring Ceiling Lower Bound).**
For EVERY finite graph `G : SimpleGraph (Fin n)` with `α(G) ≤ a` (`a ≥ 2`),
`n ≤ (a - 1) * χ(G) + ν_a(G)` and `⌈(n - ν_a(G)) / (a - 1)⌉ ≤ χ(G)`. -/
theorem saturated_chromatic_lower_bound {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 2 ≤ a) (hα : indepNumBounded G a) :
    n ≤ (a - 1) * G.chromaticNumber.toNat + packNum G a ∧
    (((n - packNum G a + (a - 2)) / (a - 1) : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨c⟩ := exists_optimal_coloring G
  set k := G.chromaticNumber.toNat
  let cls : Fin k → Finset (Fin n) := fun j => Finset.univ.filter (fun v => c v = j)
  let J_a : Finset (Fin k) := Finset.univ.filter (fun j => (cls j).card = a)
  let M_a : Finset (Finset (Fin n)) := J_a.image cls
  have hcls_inj_Ja : Set.InjOn cls (J_a : Set (Fin k)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hcard₁ : (cls j₁).card = a := (Finset.mem_filter.mp hj₁).2
    obtain ⟨v, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < (cls j₁).card)
    have hv₂ : v ∈ cls j₂ := heq ▸ hv₁
    have hc₁ : c v = j₁ := (Finset.mem_filter.mp hv₁).2
    have hc₂ : c v = j₂ := (Finset.mem_filter.mp hv₂).2
    exact hc₁.symm.trans hc₂
  have hMa_sub : M_a ⊆ indepSetsOfSize G a := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨j, hj, rfl⟩
    exact mem_indepSetsOfSize_iff.mpr ⟨colorClass_isIndepSet c j, (Finset.mem_filter.mp hj).2⟩
  have hMa_disj : isDisjointFamily M_a := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j₂, _, rfl⟩
    have hne : j₁ ≠ j₂ := fun h => hAB (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((Finset.mem_filter.mp hv₁).2).symm.trans (Finset.mem_filter.mp hv₂).2)
  have hJa_le : J_a.card ≤ packNum G a := by
    rw [← Finset.card_image_of_injOn hcls_inj_Ja]
    exact hyperPackNum_ge_card hMa_sub hMa_disj
  have hn_sum : n = ∑ j : Fin k, (cls j).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)
    simpa [cls, Fintype.card_fin] using hfib
  have hsum_le : ∑ j : Fin k, (cls j).card ≤ (a - 1) * k + J_a.card := by
    have hpt : ∀ j : Fin k, (cls j).card ≤ (a - 1) + (if j ∈ J_a then 1 else 0) := by
      intro j
      have hcard_le : (cls j).card ≤ a := hα (cls j) (mem_indepSets_iff.mpr (colorClass_isIndepSet c j))
      by_cases hj : j ∈ J_a
      · have heq : (cls j).card = a := (Finset.mem_filter.mp hj).2
        simp only [hj, ↓reduceIte]; omega
      · have hne : (cls j).card ≠ a := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp only [hj, ↓reduceIte]; omega
    calc ∑ j : Fin k, (cls j).card
        ≤ ∑ j : Fin k, ((a - 1) + if j ∈ J_a then 1 else 0) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ _j : Fin k, (a - 1)) + ∑ j : Fin k, (if j ∈ J_a then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (a - 1) * k + J_a.card := by
          simp [Finset.sum_const, Nat.mul_comm]
  have hmain : n ≤ (a - 1) * k + packNum G a := by omega
  have hceil : (n - packNum G a + (a - 2)) / (a - 1) ≤ k := by
    have h1 : 1 ≤ a - 1 := by omega
    have hrew : n - packNum G a + (a - 2) = n - packNum G a + (a - 1) - 1 := by omega
    rw [hrew, nat_le_ceil_div_iff _ _ _ h1]
    omega
  refine ⟨hmain, ?_⟩
  rw [chromaticNumber_eq_toNat_fin G]
  exact_mod_cast hceil

/-- **Theorem 11 (Exact Saturated-Phase Packing-to-Colouring Equality; Paper II Section `subsec:v6-sat-fknp`).**
If `α(G) ≤ a` (`a ≥ 2`), `M` is a maximum `a`-packing of size `ν_a(G)`, and the residual subgraph
`G[residualPool M]` admits a proper colouring using `⌈(n - a * ν_a(G)) / (a - 1)⌉` colours,
then `χ(G) = ⌈(n - ν_a(G)) / (a - 1)⌉` exactly. -/
theorem saturated_packing_cover_exact {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 2 ≤ a) (hα : indepNumBounded G a)
    {M : Finset (Finset (Fin n))} (hM : isSizePacking G a M) (hMcard : M.card = packNum G a)
    (hres : (G.induce (residualPool M : Set (Fin n))).Colorable
      (((n - a * packNum G a) + (a - 2)) / (a - 1))) :
    G.chromaticNumber = (((n - packNum G a + (a - 2)) / (a - 1) : ℕ) : ℕ∞) := by
  have hcol := coloring_extend_with_packing hM.1 hres
  have hle_n : a * packNum G a ≤ n := packNum_mul_le_n G a
  have harith : ((n - a * packNum G a) + (a - 2)) / (a - 1) + M.card =
      (n - packNum G a + (a - 2)) / (a - 1) := by
    rw [hMcard]
    have hpos : 0 < a - 1 := by omega
    have hnum : n - packNum G a + (a - 2) =
        (n - a * packNum G a + (a - 2)) + packNum G a * (a - 1) := by
      have hmul : a * packNum G a = packNum G a + packNum G a * (a - 1) := by
        have : a = 1 + (a - 1) := by omega
        calc a * packNum G a = (1 + (a - 1)) * packNum G a := by rw [← this]
          _ = packNum G a + (a - 1) * packNum G a := by ring
          _ = packNum G a + packNum G a * (a - 1) := by rw [Nat.mul_comm]
      omega
    rw [hnum, Nat.add_mul_div_right _ _ hpos]
  rw [harith] at hcol
  exact le_antisymm hcol.chromaticNumber_le (saturated_chromatic_lower_bound G ha hα).2

/-- **Theorem 12 (Exact Integer Round-Up `χ(G) = ⌈χ_f(G)⌉` via Fractional Packing Integrality; Paper II Prop. `cor:v7-sat-roundup`).**
If `α(G) ≤ a` (`a ≥ 2`), `ν_a^*(G) = ν_a(G)` (in particular whenever `indepSetsOfSize G a` is
Berge-acyclic by `berge_acyclic_fracPack_eq_pack`), and a maximum `a`-packing `M` admits a
residual colouring of size `⌈(n - a * ν_a(G)) / (a - 1)⌉`, then
`χ(G) = ⌈(n - ν_a(G)) / (a - 1)⌉ = ⌈χ_f(G)⌉₊` and `χ(G) - χ_f(G) < 1`. -/
theorem saturated_exact_roundup_from_fracPack {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 2 ≤ a) (hα : indepNumBounded G a)
    (hinteg : fracPackNum G a = (packNum G a : ℝ))
    {M : Finset (Finset (Fin n))} (hM : isSizePacking G a M) (hMcard : M.card = packNum G a)
    (hres : (G.induce (residualPool M : Set (Fin n))).Colorable
      (((n - a * packNum G a) + (a - 2)) / (a - 1))) :
    G.chromaticNumber = (Nat.ceil (fracChromaticNumber G) : ℕ∞) ∧
    G.chromaticNumber = (((n - packNum G a + (a - 2)) / (a - 1) : ℕ) : ℕ∞) ∧
    (G.chromaticNumber.toNat : ℝ) - fracChromaticNumber G < 1 := by
  have hexact := saturated_packing_cover_exact G ha hα hM hMcard hres
  have hlp := fracChromatic_saturated_lp_lower_bound G ha hα
  rw [hinteg] at hlp
  have hle_n : packNum G a ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < a))
    (packNum_mul_le_n G a)
  have hcast_sub : ((n - packNum G a : ℕ) : ℝ) = (n : ℝ) - (packNum G a : ℝ) :=
    Nat.cast_sub hle_n
  rw [← hcast_sub] at hlp
  have hceil_mono : Nat.ceil (((n - packNum G a : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) ≤
      Nat.ceil (fracChromaticNumber G) := Nat.ceil_mono hlp
  rw [nat_ceil_div_eq (n - packNum G a) (a - 1) (by omega)] at hceil_mono
  have hrew : n - packNum G a + (a - 1) - 1 = n - packNum G a + (a - 2) := by omega
  rw [hrew] at hceil_mono
  have hchi_toNat : G.chromaticNumber.toNat = (n - packNum G a + (a - 2)) / (a - 1) := by
    rw [hexact]; simp
  have hceil_le_chi : Nat.ceil (fracChromaticNumber G) ≤ G.chromaticNumber.toNat :=
    Nat.ceil_le.mpr (fracChromaticNumber_le_chromaticNumber G)
  have hceil_eq : Nat.ceil (fracChromaticNumber G) = G.chromaticNumber.toNat :=
    le_antisymm hceil_le_chi (by omega)
  have hgap : (G.chromaticNumber.toNat : ℝ) - fracChromaticNumber G < 1 := by
    rw [← hceil_eq]
    by_cases h0 : 0 ≤ fracChromaticNumber G
    · have hlt := Nat.ceil_lt_add_one h0
      linarith
    · have hge0 : 0 ≤ fracChromaticNumber G := by
        refine le_csInf (fracColorWeight_set_nonempty G) ?_
        rintro t ⟨y, hy, rfl⟩
        exact Finset.sum_nonneg fun I _ => hy.1 I
      exact absurd hge0 h0
  refine ⟨?_, hexact, hgap⟩
  rw [chromaticNumber_eq_toNat_fin G, hceil_eq]

/-- **Theorem 13 (Exact Jammed/Saturated Round-Up via Matching Dual-Price Certificate).**
If `G` admits a fractional dual-price function `w` whose total weight matches or exceeds the
`(a - 1)`-packing ceiling `(n - ν_a(G)) / (a - 1) ≤ ∑_v w(v)` and `G` admits a packing-plus-residual
proper colouring of size `⌈(n - ν_a(G)) / (a - 1)⌉`, then
`χ(G) = ⌈χ_f(G)⌉₊ = ⌈∑_v w(v)⌉₊` and `χ(G) - χ_f(G) < 1`. -/
theorem saturated_exact_roundup_from_dualPrice {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 2 ≤ a) (hα : indepNumBounded G a)
    {w : Fin n → ℝ} (hw : IsFracDualPrice G w)
    (hmatch : ((n - packNum G a : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ dualPriceSum w)
    {M : Finset (Finset (Fin n))} (hM : isSizePacking G a M) (hMcard : M.card = packNum G a)
    (hres : (G.induce (residualPool M : Set (Fin n))).Colorable
      (((n - a * packNum G a) + (a - 2)) / (a - 1))) :
    G.chromaticNumber = (Nat.ceil (fracChromaticNumber G) : ℕ∞) ∧
    G.chromaticNumber = (Nat.ceil (dualPriceSum w) : ℕ∞) ∧
    (G.chromaticNumber.toNat : ℝ) - fracChromaticNumber G < 1 := by
  have hexact := saturated_packing_cover_exact G ha hα hM hMcard hres
  have hchain := ceil_dualPrice_le_chromaticNumber G hw
  have hceil_w : (n - packNum G a + (a - 2)) / (a - 1) ≤ Nat.ceil (dualPriceSum w) := by
    have h1 := Nat.ceil_mono hmatch
    rw [nat_ceil_div_eq (n - packNum G a) (a - 1) (by omega)] at h1
    have hrew : n - packNum G a + (a - 1) - 1 = n - packNum G a + (a - 2) := by omega
    rwa [hrew] at h1
  have hceil_f : Nat.ceil (dualPriceSum w) ≤ Nat.ceil (fracChromaticNumber G) :=
    Nat.ceil_mono hchain.1
  have hchi_toNat : G.chromaticNumber.toNat = (n - packNum G a + (a - 2)) / (a - 1) := by
    rw [hexact]; simp
  have hceil_f_le : Nat.ceil (fracChromaticNumber G) ≤ G.chromaticNumber.toNat :=
    Nat.ceil_le.mpr hchain.2.1
  have hEq_f : Nat.ceil (fracChromaticNumber G) = G.chromaticNumber.toNat := by omega
  have hEq_w : Nat.ceil (dualPriceSum w) = G.chromaticNumber.toNat := by omega
  have hge0 : 0 ≤ fracChromaticNumber G := by
    refine le_csInf (fracColorWeight_set_nonempty G) ?_
    rintro t ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun I _ => hy.1 I
  have hgap : (G.chromaticNumber.toNat : ℝ) - fracChromaticNumber G < 1 := by
    rw [← hEq_f]
    linarith [Nat.ceil_lt_add_one hge0]
  refine ⟨?_, ?_, hgap⟩
  · rw [chromaticNumber_eq_toNat_fin G, hEq_f]
  · rw [chromaticNumber_eq_toNat_fin G, hEq_w]

/-! ## Section 4: Jammed-Phase Weighted Packing Identity and Dual-Price LP (Paper II Section `sec:jammed`) -/

/-- **Theorem 14 (Jammed-Phase Deterministic Lower Bound; Paper II Section `subsec:jam-embed`, line 1922).**
For every finite graph `G : SimpleGraph (Fin n)` with `α(G) ≤ a` (`a ≥ 3`, `b = a - 1`, `d = a - 2`),
`n ≤ d * χ(G) + w^*(G)` and `⌈(n - w^*(G)) / d⌉ ≤ χ(G)`. -/
theorem jammed_chromatic_lower_bound {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 3 ≤ a) (hα : indepNumBounded G a) :
    n ≤ (a - 2) * G.chromaticNumber.toNat + weightedTopTwo G a (a - 1) ∧
    (((n - weightedTopTwo G a (a - 1) + (a - 3)) / (a - 2) : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨c⟩ := exists_optimal_coloring G
  set k := G.chromaticNumber.toNat
  set b := a - 1
  set d := a - 2
  let cls : Fin k → Finset (Fin n) := fun j => Finset.univ.filter (fun v => c v = j)
  let J_a : Finset (Fin k) := Finset.univ.filter (fun j => (cls j).card = a)
  let J_b : Finset (Fin k) := Finset.univ.filter (fun j => (cls j).card = b)
  let J_ab := J_a ∪ J_b
  let M_ab := J_ab.image cls
  have hcls_inj : Set.InjOn cls (J_ab : Set (Fin k)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hpos : 0 < (cls j₁).card := by
      rcases Finset.mem_union.mp hj₁ with h1 | h1
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    obtain ⟨v, hv₁⟩ := Finset.card_pos.mp hpos
    have hv₂ : v ∈ cls j₂ := heq ▸ hv₁
    exact ((Finset.mem_filter.mp hv₁).2).symm.trans (Finset.mem_filter.mp hv₂).2
  have hMab_sub : M_ab ⊆ indepSetsOfSize G a ∪ indepSetsOfSize G b := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨j, hj, rfl⟩
    rcases Finset.mem_union.mp hj with hja | hjb
    · exact Finset.mem_union_left _ (mem_indepSetsOfSize_iff.mpr
        ⟨colorClass_isIndepSet c j, (Finset.mem_filter.mp hja).2⟩)
    · exact Finset.mem_union_right _ (mem_indepSetsOfSize_iff.mpr
        ⟨colorClass_isIndepSet c j, (Finset.mem_filter.mp hjb).2⟩)
  have hMab_disj : isDisjointFamily M_ab := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j₂, _, rfl⟩
    have hne : j₁ ≠ j₂ := fun h => hAB (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((Finset.mem_filter.mp hv₁).2).symm.trans (Finset.mem_filter.mp hv₂).2)
  have hMa_eq : M_ab.filter (fun I => I.card = a) = J_a.image cls := by
    ext I
    simp only [M_ab, J_ab, Finset.mem_filter, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hcard⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcard⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, Or.inl hj, rfl⟩, (Finset.mem_filter.mp hj).2⟩
  have hMb_eq : M_ab.filter (fun I => I.card = b) = J_b.image cls := by
    ext I
    simp only [M_ab, J_ab, Finset.mem_filter, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hcard⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcard⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, Or.inr hj, rfl⟩, (Finset.mem_filter.mp hj).2⟩
  have hwt_le : 2 * J_a.card + J_b.card ≤ weightedTopTwo G a b := by
    have hca : (M_ab.filter (fun I => I.card = a)).card = J_a.card := by
      rw [hMa_eq]
      exact Finset.card_image_of_injOn (hcls_inj.mono (by intro j hj; exact Finset.mem_union_left _ hj))
    have hcb : (M_ab.filter (fun I => I.card = b)).card = J_b.card := by
      rw [hMb_eq]
      exact Finset.card_image_of_injOn (hcls_inj.mono (by intro j hj; exact Finset.mem_union_right _ hj))
    rw [← hca, ← hcb]
    unfold weightedTopTwo
    exact Finset.le_sup (f := fun M => 2 * (M.filter (fun I => I.card = a)).card +
        (M.filter (fun I => I.card = b)).card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMab_sub, hMab_disj⟩)
  have hn_sum : n = ∑ j : Fin k, (cls j).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)
    simpa [cls, Fintype.card_fin] using hfib
  have hsum_le : ∑ j : Fin k, (cls j).card ≤ d * k + 2 * J_a.card + J_b.card := by
    have hpt : ∀ j : Fin k, (cls j).card ≤
        d + (if j ∈ J_a then 2 else 0) + (if j ∈ J_b then 1 else 0) := by
      intro j
      have hcard_le : (cls j).card ≤ a := hα (cls j) (mem_indepSets_iff.mpr (colorClass_isIndepSet c j))
      by_cases hja : j ∈ J_a
      · have heqa : (cls j).card = a := (Finset.mem_filter.mp hja).2
        have hnotb : j ∉ J_b := fun hjb => by
          have := (Finset.mem_filter.mp hjb).2; omega
        simp only [hja, hnotb, ↓reduceIte]; omega
      · by_cases hjb : j ∈ J_b
        · have heqb : (cls j).card = b := (Finset.mem_filter.mp hjb).2
          simp only [hja, hjb, ↓reduceIte]; omega
        · have hnea : (cls j).card ≠ a := fun h => hja (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hneb : (cls j).card ≠ b := fun h => hjb (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp only [hja, hjb, ↓reduceIte]; omega
    calc ∑ j : Fin k, (cls j).card
        ≤ ∑ j : Fin k, (d + (if j ∈ J_a then 2 else 0) + (if j ∈ J_b then 1 else 0)) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ _j : Fin k, d) + (∑ j : Fin k, if j ∈ J_a then 2 else 0) +
          (∑ j : Fin k, if j ∈ J_b then 1 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = d * k + 2 * J_a.card + J_b.card := by
          have h1 : (∑ _j : Fin k, d) = d * k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
          have h2 : (∑ j : Fin k, if j ∈ J_a then 2 else 0) = 2 * J_a.card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
            have hfilt : (Finset.univ : Finset (Fin k)).filter (fun j => j ∈ J_a) = J_a := by
              ext j; simp
            rw [hfilt]
          have h3 : (∑ j : Fin k, if j ∈ J_b then 1 else 0) = J_b.card := by
            simp
          rw [h1, h2, h3]
  have hmain : n ≤ d * k + weightedTopTwo G a b := by omega
  have hceil : (n - weightedTopTwo G a b + (a - 3)) / d ≤ k := by
    have h1 : 1 ≤ d := by omega
    have hrew : n - weightedTopTwo G a b + (a - 3) = n - weightedTopTwo G a b + d - 1 := by omega
    rw [hrew, nat_le_ceil_div_iff _ _ _ h1]
    omega
  refine ⟨hmain, ?_⟩
  rw [chromaticNumber_eq_toNat_fin G]
  exact_mod_cast hceil

/-- **Theorem 15 (Exact Jammed-Phase Packing-to-Colouring Formula; Paper II Theorem `thm:jammed-clt`, line 1926).**
If `α(G) ≤ a` (`a ≥ 3`, `b = a - 1`, `d = a - 2`), `M ⊆ ℐ_a(G) ∪ ℐ_b(G)` is a pairwise disjoint
family achieving `2|M_a| + |M_b| = w^*(G)`, and `G[residualPool M]` admits a proper colouring
using `⌈|residualPool M| / d⌉` colours, then `χ(G) = ⌈(n - w^*(G)) / d⌉` exactly. -/
theorem jammed_packing_cover_exact {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 3 ≤ a) (hα : indepNumBounded G a)
    {M : Finset (Finset (Fin n))}
    (hMsub : M ⊆ indepSetsOfSize G a ∪ indepSetsOfSize G (a - 1))
    (hMdisj : isDisjointFamily M)
    (hMopt : 2 * (M.filter (fun I => I.card = a)).card +
      (M.filter (fun I => I.card = a - 1)).card = weightedTopTwo G a (a - 1))
    (hres : (G.induce (residualPool M : Set (Fin n))).Colorable
      (((residualPool M).card + (a - 3)) / (a - 2))) :
    G.chromaticNumber = (((n - weightedTopTwo G a (a - 1) + (a - 3)) / (a - 2) : ℕ) : ℕ∞) := by
  have hMindep : isIndepPacking G M := by
    refine ⟨hMdisj, fun I hI => ?_⟩
    rcases Finset.mem_union.mp (hMsub hI) with hIa | hIb
    · exact (mem_indepSetsOfSize_iff.mp hIa).1
    · exact (mem_indepSetsOfSize_iff.mp hIb).1
  have hcol := coloring_extend_with_packing hMindep hres
  set Ma := M.filter (fun I => I.card = a)
  set Mb := M.filter (fun I => I.card = a - 1)
  have hdisj_ab : Disjoint Ma Mb := by
    rw [Finset.disjoint_left]
    intro I hIa hIb
    have h1 := (Finset.mem_filter.mp hIa).2
    have h2 := (Finset.mem_filter.mp hIb).2
    omega
  have hunion_M : Ma ∪ Mb = M := by
    ext I
    simp only [Ma, Mb, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hI, _⟩ | ⟨hI, _⟩) <;> exact hI
    · intro hI
      rcases Finset.mem_union.mp (hMsub hI) with hIa | hIb
      · exact Or.inl ⟨hI, (mem_indepSetsOfSize_iff.mp hIa).2⟩
      · exact Or.inr ⟨hI, (mem_indepSetsOfSize_iff.mp hIb).2⟩
  have hMcard : M.card = Ma.card + Mb.card := by
    rw [← hunion_M, Finset.card_union_of_disjoint hdisj_ab]
  have hbi_card : (M.biUnion id).card = a * Ma.card + (a - 1) * Mb.card := by
    rw [card_biUnion_disjoint hMdisj, ← hunion_M, Finset.sum_union hdisj_ab]
    have h1 : ∑ I ∈ Ma, I.card = a * Ma.card := by
      calc ∑ I ∈ Ma, I.card = ∑ _I ∈ Ma, a :=
            Finset.sum_congr rfl fun I hI => (Finset.mem_filter.mp hI).2
        _ = a * Ma.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h2 : ∑ I ∈ Mb, I.card = (a - 1) * Mb.card := by
      calc ∑ I ∈ Mb, I.card = ∑ _I ∈ Mb, (a - 1) :=
            Finset.sum_congr rfl fun I hI => (Finset.mem_filter.mp hI).2
        _ = (a - 1) * Mb.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [h1, h2]
  have hbi_le_n : (M.biUnion id).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (M.biUnion id)
  have hres_card : (residualPool M).card = n - (a * Ma.card + (a - 1) * Mb.card) := by
    unfold residualPool
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hbi_card]
  have harith : ((residualPool M).card + (a - 3)) / (a - 2) + M.card =
      (n - weightedTopTwo G a (a - 1) + (a - 3)) / (a - 2) := by
    have hpos : 0 < a - 2 := by omega
    have hnum : n - weightedTopTwo G a (a - 1) + (a - 3) =
        ((residualPool M).card + (a - 3)) + M.card * (a - 2) := by
      rw [hres_card, hMcard, ← hMopt]
      have hdecomp : a * Ma.card + (a - 1) * Mb.card =
          (2 * Ma.card + Mb.card) + (Ma.card + Mb.card) * (a - 2) := by
        have ha1 : a = (a - 2) + 2 := by omega
        have hb1 : a - 1 = (a - 2) + 1 := by omega
        calc a * Ma.card + (a - 1) * Mb.card
            = ((a - 2) + 2) * Ma.card + ((a - 2) + 1) * Mb.card := by rw [← ha1, ← hb1]
          _ = (2 * Ma.card + Mb.card) + (Ma.card + Mb.card) * (a - 2) := by ring
      omega
    rw [hnum, Nat.add_mul_div_right _ _ hpos]
  rw [harith] at hcol
  exact le_antisymm hcol.chromaticNumber_le (jammed_chromatic_lower_bound G ha hα).2

/-- **Theorem 16 (Weighted Top-Two Packing Sandwich; Paper II Section `subsec:jam-embed`, line 1930).**
For every finite graph `G : SimpleGraph (Fin n)` and `b < a`,
`ν_b(G) ≤ w^*(G) ≤ ν_b(G) + 2 N_a(G)`. -/
theorem weightedTopTwo_sandwiched_by_packNum_and_Na {n a b : ℕ} (G : SimpleGraph (Fin n))
    (hba : b < a) :
    packNum G b ≤ weightedTopTwo G a b ∧
    weightedTopTwo G a b ≤ packNum G b + 2 * (indepSetsOfSize G a).card := by
  constructor
  · obtain ⟨M, hsub, hdisj, hcard⟩ := exists_max_hyperPack (indepSetsOfSize G b)
    have hMsub : M ⊆ indepSetsOfSize G a ∪ indepSetsOfSize G b :=
      hsub.trans Finset.subset_union_right
    have hMb : M.filter (fun I => I.card = b) = M := by
      rw [Finset.filter_eq_self]
      intro I hI; exact (mem_indepSetsOfSize_iff.mp (hsub hI)).2
    have hle := Finset.le_sup
      (f := fun M => 2 * (M.filter (fun I => I.card = a)).card +
        (M.filter (fun I => I.card = b)).card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMsub, hdisj⟩)
    rw [hMb, hcard] at hle
    exact le_trans (Nat.le_add_left _ _) hle
  · unfold weightedTopTwo
    refine Finset.sup_le fun M hM => ?_
    rcases Finset.mem_filter.mp hM with ⟨hpow, hdisj⟩
    have hsub := Finset.mem_powerset.mp hpow
    have hMa_sub : M.filter (fun I => I.card = a) ⊆ indepSetsOfSize G a := by
      intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hIM, hcard⟩
      rcases Finset.mem_union.mp (hsub hIM) with hIa | hIb
      · exact hIa
      · have := (mem_indepSetsOfSize_iff.mp hIb).2; omega
    have hMb_sub : M.filter (fun I => I.card = b) ⊆ indepSetsOfSize G b := by
      intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hIM, hcard⟩
      rcases Finset.mem_union.mp (hsub hIM) with hIa | hIb
      · have := (mem_indepSetsOfSize_iff.mp hIa).2; omega
      · exact hIb
    have hMb_disj : isDisjointFamily (M.filter (fun I => I.card = b)) :=
      fun A hA B hB hne => hdisj A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne
    have hle_b : (M.filter (fun I => I.card = b)).card ≤ packNum G b :=
      hyperPackNum_ge_card hMb_sub hMb_disj
    have hle_a : (M.filter (fun I => I.card = a)).card ≤ (indepSetsOfSize G a).card :=
      Finset.card_le_card hMa_sub
    omega

/-- **Theorem 17 (Weak LP Duality for Jammed Weighted Packing LP; Paper II Prop. `prop:jam-lp`).**
For every finite graph `G : SimpleGraph (Fin n)` with `b < a`, every feasible fractional
`(a, b)`-packing `x`, and every feasible dual price `y`,
`2 ∑_{W ∈ 𝒜} x_W + ∑_{W ∈ ℬ} x_W ≤ ∑_v y_v`. -/
theorem jammed_lp_weak_duality {n a b : ℕ} (G : SimpleGraph (Fin n)) (hba : b < a)
    {x : Finset (Fin n) → ℝ} {y : Fin n → ℝ}
    (hx : IsJammedFracPacking G a b x) (hy : IsJammedFracDual G a b y) :
    jammedPrimalObj G a b x ≤ ∑ v : Fin n, y v := by
  have hdisj_AB : Disjoint (indepSetsOfSize G a) (indepSetsOfSize G b) := by
    rw [Finset.disjoint_left]
    intro W hWa hWb
    have h1 := (mem_indepSetsOfSize_iff.mp hWa).2
    have h2 := (mem_indepSetsOfSize_iff.mp hWb).2
    omega
  calc jammedPrimalObj G a b x
      = ∑ W ∈ indepSetsOfSize G a, 2 * x W + ∑ W ∈ indepSetsOfSize G b, 1 * x W := by
        unfold jammedPrimalObj
        rw [Finset.mul_sum]; simp
    _ ≤ ∑ W ∈ indepSetsOfSize G a, (∑ v ∈ W, y v) * x W +
        ∑ W ∈ indepSetsOfSize G b, (∑ v ∈ W, y v) * x W := by
        refine add_le_add ?_ ?_
        · exact Finset.sum_le_sum fun W hW =>
            mul_le_mul_of_nonneg_right (hy.2.1 W hW) (hx.1 W)
        · exact Finset.sum_le_sum fun W hW =>
            mul_le_mul_of_nonneg_right (hy.2.2 W hW) (hx.1 W)
    _ = ∑ W ∈ indepSetsOfSize G a ∪ indepSetsOfSize G b, (∑ v ∈ W, y v) * x W :=
        (Finset.sum_union hdisj_AB).symm
    _ = ∑ W ∈ indepSetsOfSize G a ∪ indepSetsOfSize G b,
          ∑ v : Fin n, (if v ∈ W then y v * x W else 0) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun v : Fin n => v ∈ W) = W := by ext v; simp
        rw [hfilt]
    _ = ∑ v : Fin n, ∑ W ∈ indepSetsOfSize G a ∪ indepSetsOfSize G b,
          (if v ∈ W then y v * x W else 0) := Finset.sum_comm
    _ = ∑ v : Fin n, y v * (∑ W ∈ indepSetsOfSize G a ∪ indepSetsOfSize G b,
          if v ∈ W then x W else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => by split_ifs <;> ring
    _ ≤ ∑ v : Fin n, y v * 1 :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hx.2.2 v) (hy.1 v)
    _ = ∑ v : Fin n, y v := by simp

/-- **Theorem 18 (Exact Jammed LP Value, Optimal Dual, and Absence of Cheap `b`-Subsets; Paper II Prop. `prop:jam-lp`).**
Suppose `a ≥ 2`, `b = a - 1`, all present `a`-sets `𝒜 = indepSetsOfSize G a` are pairwise disjoint
with union `U = 𝒜.biUnion id`, and there exists a fractional perfect `b`-matching `xb` on `V \ U`.
Then:
1. Setting `x = 1` on `𝒜` and `xb` on `ℬ` yields a primal-feasible packing of exact objective
   `n / b + (2 - a / b) * N_a`, and setting `y₀(v) = 2 / a` on `U` and `1 / b` on `V \ U` yields a
   dual-feasible price of the EXACT same objective (hence both are LP-optimal).
2. For ANY optimal dual `y` (`∑_v y_v = n / b + (2 - a / b) * N_a`) satisfying `y_v = 1 / b` off `U`,
   we have `∑_{u ∈ W} y_u = 2` for every present `a`-set `W ∈ 𝒜`; and if every `u ∈ U` lies in some
   present `b`-set whose remaining `b - 1` vertices lie in `V \ U`, then `y_u ≥ 1 / b` for ALL
   `u ∈ U`, and NO `b`-subset `B ⊆ Fin n` (present or absent) has dual price `∑_{v ∈ B} y_v < 1`. -/
theorem jammed_lp_exact_value_and_no_cheap_b_set {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 2 ≤ a)
    (hA_disj : isDisjointFamily (indepSetsOfSize G a))
    {xb : Finset (Fin n) → ℝ}
    (hxb_nn : ∀ W, 0 ≤ xb W)
    (hxb_supp : ∀ W, W ∉ indepSetsOfSize G (a - 1) → xb W = 0)
    (hxb_out : ∀ v : Fin n, v ∉ (indepSetsOfSize G a).biUnion id →
      (∑ W ∈ indepSetsOfSize G (a - 1), if v ∈ W then xb W else 0) = 1)
    (hxb_in : ∀ v : Fin n, v ∈ (indepSetsOfSize G a).biUnion id →
      (∑ W ∈ indepSetsOfSize G (a - 1), if v ∈ W then xb W else 0) = 0) :
    let b := a - 1
    let 𝒜 := indepSetsOfSize G a
    let U := 𝒜.biUnion id
    let lpVal : ℝ := (n : ℝ) / (b : ℝ) + (2 - (a : ℝ) / (b : ℝ)) * (𝒜.card : ℝ)
    (∃ x, IsJammedFracPacking G a b x ∧ jammedPrimalObj G a b x = lpVal) ∧
    (∃ y₀, IsJammedFracDual G a b y₀ ∧ (∑ v : Fin n, y₀ v) = lpVal) ∧
    (∀ y, IsJammedFracDual G a b y → (∑ v : Fin n, y v) = lpVal →
      (∀ v : Fin n, v ∉ U → y v = 1 / (b : ℝ)) →
      (∀ W ∈ 𝒜, ∑ u ∈ W, y u = 2) ∧
      ((∀ u ∈ U, ∃ B ∈ indepSetsOfSize G b, u ∈ B ∧ B.erase u ⊆ Finset.univ \ U) →
        (∀ u ∈ U, 1 / (b : ℝ) ≤ y u) ∧
        (∀ B : Finset (Fin n), B.card = b → (1 : ℝ) ≤ ∑ v ∈ B, y v))) := by
  dsimp only
  set b := a - 1
  set 𝒜 := indepSetsOfSize G a
  set ℬ := indepSetsOfSize G b
  set U := 𝒜.biUnion id
  have hb_pos_nat : 1 ≤ b := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos_nat
  have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hba : b < a := by omega
  have hdisj_AB : Disjoint 𝒜 ℬ := by
    rw [Finset.disjoint_left]
    intro W hWa hWb
    have h1 := (mem_indepSetsOfSize_iff.mp hWa).2
    have h2 := (mem_indepSetsOfSize_iff.mp hWb).2
    omega
  have hU_card : U.card = a * 𝒜.card := by
    rw [card_biUnion_disjoint hA_disj]
    calc ∑ W ∈ 𝒜, W.card = ∑ _W ∈ 𝒜, a :=
          Finset.sum_congr rfl fun W hW => (mem_indepSetsOfSize_iff.mp hW).2
      _ = a * 𝒜.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hU_le : U.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ U
  have hUc_card : ((Finset.univ \ U).card : ℝ) = (n : ℝ) - (a : ℝ) * (𝒜.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hU_le, hU_card]
    push_cast; rfl
  -- Part 1a: Primal witness
  let x : Finset (Fin n) → ℝ := fun W => if W ∈ 𝒜 then 1 else xb W
  have hx_feas : IsJammedFracPacking G a b x := by
    refine ⟨fun W => by simp only [x]; split_ifs; norm_num; exact hxb_nn W, ?_, ?_⟩
    · intro W hnot
      have hnotA : W ∉ 𝒜 := fun h => hnot (Finset.mem_union_left _ h)
      have hnotB : W ∉ ℬ := fun h => hnot (Finset.mem_union_right _ h)
      simp [x, hnotA, hxb_supp W hnotB]
    · intro v
      rw [Finset.sum_union hdisj_AB]
      have hBpart : ∑ W ∈ ℬ, (if v ∈ W then x W else 0) =
          ∑ W ∈ ℬ, (if v ∈ W then xb W else 0) := by
        refine Finset.sum_congr rfl fun W hW => ?_
        have hnotA : W ∉ 𝒜 := Finset.disjoint_right.mp hdisj_AB hW
        simp [x, hnotA]
      rw [hBpart]
      by_cases hvU : v ∈ U
      · rw [hxb_in v hvU, add_zero]
        rcases Finset.mem_biUnion.mp hvU with ⟨W₀, hW₀A, hvW₀⟩
        simp only [id_eq] at hvW₀
        have hsumA : ∑ W ∈ 𝒜, (if v ∈ W then x W else 0) = 1 := by
          rw [Finset.sum_eq_single W₀]
          · simp only [x, hW₀A, hvW₀, ↓reduceIte]
          · intro W hWA hne
            have hvnot : v ∉ W := Finset.disjoint_left.mp (hA_disj W₀ hW₀A W hWA hne.symm) hvW₀
            simp [hvnot]
          · intro hnot; exact absurd hW₀A hnot
        linarith
      · rw [hxb_out v hvU]
        have hsumA : ∑ W ∈ 𝒜, (if v ∈ W then x W else 0) = 0 := by
          refine Finset.sum_eq_zero fun W hWA => ?_
          have hvnot : v ∉ W := fun hv => hvU (Finset.mem_biUnion.mpr ⟨W, hWA, hv⟩)
          simp [hvnot]
        linarith
  have hxb_sum : ∑ W ∈ ℬ, xb W = ((n : ℝ) - (a : ℝ) * (𝒜.card : ℝ)) / (b : ℝ) := by
    have hmul : (b : ℝ) * (∑ W ∈ ℬ, xb W) = (n : ℝ) - (a : ℝ) * (𝒜.card : ℝ) := by
      calc (b : ℝ) * (∑ W ∈ ℬ, xb W)
          = ∑ W ∈ ℬ, (W.card : ℝ) * xb W := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun W hW => by
              rw [(mem_indepSetsOfSize_iff.mp hW).2]
        _ = ∑ W ∈ ℬ, ∑ v : Fin n, (if v ∈ W then xb W else 0) := by
            refine Finset.sum_congr rfl fun W _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt : Finset.univ.filter (fun v : Fin n => v ∈ W) = W := by ext v; simp
            rw [hfilt]
        _ = ∑ v : Fin n, ∑ W ∈ ℬ, (if v ∈ W then xb W else 0) := Finset.sum_comm
        _ = ∑ v ∈ U, (∑ W ∈ ℬ, if v ∈ W then xb W else 0) +
            ∑ v ∈ Finset.univ \ U, (∑ W ∈ ℬ, if v ∈ W then xb W else 0) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.subset_univ U)]
        _ = ∑ _v ∈ U, (0 : ℝ) + ∑ _v ∈ Finset.univ \ U, (1 : ℝ) := by
            congr 1
            · exact Finset.sum_congr rfl fun v hv => hxb_in v hv
            · exact Finset.sum_congr rfl fun v hv => hxb_out v (Finset.mem_sdiff.mp hv).2
        _ = ((Finset.univ \ U).card : ℝ) := by simp
        _ = (n : ℝ) - (a : ℝ) * (𝒜.card : ℝ) := hUc_card
    exact (eq_div_iff hb_ne).mpr (by linarith)
  have hx_obj : jammedPrimalObj G a b x =
      (n : ℝ) / (b : ℝ) + (2 - (a : ℝ) / (b : ℝ)) * (𝒜.card : ℝ) := by
    unfold jammedPrimalObj
    have hA : ∑ W ∈ 𝒜, x W = (𝒜.card : ℝ) := by
      have : ∑ W ∈ 𝒜, x W = ∑ _W ∈ 𝒜, (1 : ℝ) :=
        Finset.sum_congr rfl fun W hW => by simp [x, hW]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ W ∈ ℬ, x W = ∑ W ∈ ℬ, xb W :=
      Finset.sum_congr rfl fun W hW => by
        have hnotA : W ∉ 𝒜 := Finset.disjoint_right.mp hdisj_AB hW
        simp [x, hnotA]
    rw [hA, hB, hxb_sum]
    field_simp [hb_ne]
    ring
  -- Part 1b: Dual witness y₀
  let y₀ : Fin n → ℝ := fun v => if v ∈ U then 2 / (a : ℝ) else 1 / (b : ℝ)
  have hy₀_ge : ∀ v : Fin n, 1 / (b : ℝ) ≤ y₀ v := by
    intro v
    simp only [y₀]
    split_ifs
    · rw [div_le_div_iff₀ hb_pos ha_pos]
      have hnat : a ≤ 2 * b := by omega
      have hreal : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hnat
      linarith
    · exact le_rfl
  have hy₀_feas : IsJammedFracDual G a b y₀ := by
    refine ⟨fun v => by simp only [y₀]; split_ifs <;> positivity, ?_, ?_⟩
    · intro W hW
      have hWU : W ⊆ U := fun v hv => Finset.mem_biUnion.mpr ⟨W, hW, hv⟩
      have hsum : ∑ v ∈ W, y₀ v = (W.card : ℝ) * (2 / (a : ℝ)) := by
        have : ∑ v ∈ W, y₀ v = ∑ _v ∈ W, (2 / (a : ℝ)) :=
          Finset.sum_congr rfl fun v hv => by simp [y₀, hWU hv]
        rw [this, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, (mem_indepSetsOfSize_iff.mp hW).2]
      field_simp [ha_ne]
      exact le_rfl
    · intro W hW
      calc (1 : ℝ) = (b : ℝ) * (1 / (b : ℝ)) := by field_simp [hb_ne]
        _ = ∑ _v ∈ W, (1 / (b : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, (mem_indepSetsOfSize_iff.mp hW).2]
        _ ≤ ∑ v ∈ W, y₀ v := Finset.sum_le_sum fun v _ => hy₀_ge v
  have hy₀_sum : ∑ v : Fin n, y₀ v =
      (n : ℝ) / (b : ℝ) + (2 - (a : ℝ) / (b : ℝ)) * (𝒜.card : ℝ) := by
    have hsplit : ∑ v : Fin n, y₀ v = ∑ v ∈ U, y₀ v + ∑ v ∈ Finset.univ \ U, y₀ v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    rw [hsplit]
    have h1 : ∑ v ∈ U, y₀ v = (U.card : ℝ) * (2 / (a : ℝ)) := by
      have : ∑ v ∈ U, y₀ v = ∑ _v ∈ U, (2 / (a : ℝ)) :=
        Finset.sum_congr rfl fun v hv => by simp [y₀, hv]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ Finset.univ \ U, y₀ v = ((Finset.univ \ U).card : ℝ) * (1 / (b : ℝ)) := by
      have : ∑ v ∈ Finset.univ \ U, y₀ v = ∑ _v ∈ Finset.univ \ U, (1 / (b : ℝ)) :=
        Finset.sum_congr rfl fun v hv => by simp [y₀, (Finset.mem_sdiff.mp hv).2]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, hU_card, hUc_card]
    push_cast
    field_simp [ha_ne, hb_ne]
    ring
  -- Part 2: Properties of ANY optimal dual `y` with `y_v = 1/b` off `U`
  refine ⟨⟨x, hx_feas, hx_obj⟩, ⟨y₀, hy₀_feas, hy₀_sum⟩, ?_⟩
  intro y hy hy_opt hy_off
  have hsum_U : ∑ v ∈ U, y v = 2 * (𝒜.card : ℝ) := by
    have hsplit : ∑ v : Fin n, y v = ∑ v ∈ U, y v + ∑ v ∈ Finset.univ \ U, y v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    have hoff_sum : ∑ v ∈ Finset.univ \ U, y v =
        ((n : ℝ) - (a : ℝ) * (𝒜.card : ℝ)) / (b : ℝ) := by
      have : ∑ v ∈ Finset.univ \ U, y v = ∑ _v ∈ Finset.univ \ U, (1 / (b : ℝ)) :=
        Finset.sum_congr rfl fun v hv => hy_off v (Finset.mem_sdiff.mp hv).2
      rw [this, Finset.sum_const, nsmul_eq_mul, hUc_card, mul_one_div]
    rw [hsplit, hoff_sum] at hy_opt
    have : (n : ℝ) / (b : ℝ) + (2 - (a : ℝ) / (b : ℝ)) * (𝒜.card : ℝ) =
        2 * (𝒜.card : ℝ) + ((n : ℝ) - (a : ℝ) * (𝒜.card : ℝ)) / (b : ℝ) := by
      field_simp [hb_ne]; ring
    linarith
  have hsum_blocks : ∑ W ∈ 𝒜, ∑ u ∈ W, y u = 2 * (𝒜.card : ℝ) := by
    rw [← Finset.sum_biUnion (fun A hA B hB hne => hA_disj A hA B hB hne)]
    exact hsum_U
  have hW_eq2 : ∀ W ∈ 𝒜, ∑ u ∈ W, y u = 2 := by
    intro W hW
    by_contra hne
    have hgt : 2 < ∑ u ∈ W, y u := lt_of_le_of_ne (hy.2.1 W hW) (Ne.symm hne)
    have hsum_gt : 2 * (𝒜.card : ℝ) < ∑ W' ∈ 𝒜, ∑ u ∈ W', y u := by
      calc 2 * (𝒜.card : ℝ) = ∑ _W' ∈ 𝒜, (2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ < ∑ W' ∈ 𝒜, ∑ u ∈ W', y u :=
            Finset.sum_lt_sum (fun W' hW' => hy.2.1 W' hW') ⟨W, hW, hgt⟩
    linarith
  refine ⟨hW_eq2, fun hcover => ?_⟩
  have hy_u_ge : ∀ u ∈ U, 1 / (b : ℝ) ≤ y u := by
    intro u hu
    obtain ⟨B, hBB, huB, hBer⟩ := hcover u hu
    have hB1 : (1 : ℝ) ≤ ∑ v ∈ B, y v := hy.2.2 B hBB
    rw [← Finset.add_sum_erase B y huB] at hB1
    have hcard_er : (B.erase u).card = b - 1 := by
      rw [Finset.card_erase_of_mem huB, (mem_indepSetsOfSize_iff.mp hBB).2]
    have hsum_er : ∑ v ∈ B.erase u, y v = ((b - 1 : ℕ) : ℝ) * (1 / (b : ℝ)) := by
      have : ∑ v ∈ B.erase u, y v = ∑ _v ∈ B.erase u, (1 / (b : ℝ)) :=
        Finset.sum_congr rfl fun v hv => hy_off v (Finset.mem_sdiff.mp (hBer hv)).2
      rw [this, Finset.sum_const, nsmul_eq_mul, hcard_er]
    rw [hsum_er] at hB1
    have hb_split : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      have : (b - 1) + 1 = b := by omega
      have hcast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast this
      linarith
    rw [hb_split] at hB1
    have hcalc : ((b : ℝ) - 1) * (1 / (b : ℝ)) = 1 - 1 / (b : ℝ) := by
      field_simp [hb_ne]
    linarith
  refine ⟨hy_u_ge, fun B hBcard => ?_⟩
  have hall_ge : ∀ v : Fin n, 1 / (b : ℝ) ≤ y v := by
    intro v
    by_cases hv : v ∈ U
    · exact hy_u_ge v hv
    · rw [hy_off v hv]
  calc (1 : ℝ) = (b : ℝ) * (1 / (b : ℝ)) := by field_simp [hb_ne]
    _ = ∑ _v ∈ B, (1 / (b : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hBcard]
    _ ≤ ∑ v ∈ B, y v := Finset.sum_le_sum fun v _ => hall_ge v

/-! ## Section 5: Top-Layer Deficit, Edge Monotonicity, and Exact Finite `G(n, p)` / `G(n, m)` Conditioning -/

/-- **Theorem 19 (Top-Layer Deletion Bounds for `χ` and `ν_b`; Paper II Prop. `prop:jam-cond-top`, line 1738).**
For any finite graph `G : SimpleGraph (Fin n)` and any disjoint independent `a`-packing `M`
with residual vertex set `R = residualPool M`:
1. `χ(G[R]) ≤ χ(G) ≤ χ(G[R]) + |M|` (so `0 ≤ χ(G) - χ(G[R]) ≤ |M| ≤ ν_a(G)`), and
2. `ν_b(G[R]) ≤ ν_b(G) ≤ ν_b(G[R]) + a * |M|` (so `0 ≤ ν_b(G) - ν_b(G[R]) ≤ a * |M|`). -/
theorem top_layer_deletion_chromatic_and_pack_bounds {n a b : ℕ} (G : SimpleGraph (Fin n))
    {M : Finset (Finset (Fin n))} (hM : isSizePacking G a M) :
    let R := residualPool M
    (G.induce (R : Set (Fin n))).chromaticNumber ≤ G.chromaticNumber ∧
    G.chromaticNumber ≤ (G.induce (R : Set (Fin n))).chromaticNumber + (M.card : ℕ∞) ∧
    packNumIn G R b ≤ packNum G b ∧
    packNum G b ≤ packNumIn G R b + a * M.card := by
  dsimp only
  set R := residualPool M
  -- 1a. Induced subgraph monotonicity for χ
  have hchi_le : (G.induce (R : Set (Fin n))).chromaticNumber ≤ G.chromaticNumber :=
    SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Embedding.induce (R : Set (Fin n))).toHom
  -- 1b. Upper bound χ(G) ≤ χ(G[R]) + |M|
  have hR_ne_top : (G.induce (R : Set (Fin n))).chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
      ⟨Fintype.card R, (G.induce (R : Set (Fin n))).colorable_of_fintype⟩
  have hR_col : (G.induce (R : Set (Fin n))).Colorable
      (G.induce (R : Set (Fin n))).chromaticNumber.toNat :=
    (G.induce (R : Set (Fin n))).colorable_chromaticNumber_of_fintype
  have hchi_ub : G.chromaticNumber ≤ (G.induce (R : Set (Fin n))).chromaticNumber + (M.card : ℕ∞) := by
    have hcol := (coloring_extend_with_packing hM.1 hR_col).chromaticNumber_le
    rw [Nat.cast_add, ENat.natCast_toNat hR_ne_top] at hcol
    exact hcol
  -- 2a. packNumIn G R b ≤ packNum G b
  have hpack_le : packNumIn G R b ≤ packNum G b := by
    unfold packNumIn packNum
    obtain ⟨N, hNsub, hNdisj, hNcard⟩ :=
      exists_max_hyperPack ((indepSetsOfSize G b).filter (fun I => I ⊆ R))
    rw [← hNcard]
    exact hyperPackNum_ge_card (hNsub.trans (Finset.filter_subset _ _)) hNdisj
  -- 2b. packNum G b ≤ packNumIn G R b + a * M.card
  have hpack_ub : packNum G b ≤ packNumIn G R b + a * M.card := by
    obtain ⟨N, ⟨⟨hNdisj, hNind⟩, hNsz⟩, hNcard⟩ := exists_max_packNum G b
    set U := M.biUnion id
    let N_keep := N.filter (fun I => I ⊆ R)
    let N_hit := N.filter (fun I => ¬ I ⊆ R)
    have hN_split : N.card = N_keep.card + N_hit.card := by
      have hunion : N_keep ∪ N_hit = N := by
        ext I; simp only [N_keep, N_hit, Finset.mem_union, Finset.mem_filter]
        by_cases h : I ⊆ R <;> simp [h]
      have hdisj_kh : Disjoint N_keep N_hit := by
        rw [Finset.disjoint_left]
        intro I h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← hunion, Finset.card_union_of_disjoint hdisj_kh]
    have hkeep_le : N_keep.card ≤ packNumIn G R b := by
      refine hyperPackNum_ge_card ?_ ?_
      · intro I hI
        rcases Finset.mem_filter.mp hI with ⟨hIN, hIR⟩
        exact Finset.mem_filter.mpr ⟨mem_indepSetsOfSize_iff.mpr ⟨hNind I hIN, hNsz I hIN⟩, hIR⟩
      · intro A hA B hB hne
        exact hNdisj A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne
    have hhit_ex : ∀ I ∈ N_hit, ∃ v ∈ I, v ∈ U := by
      intro I hI
      have hnotR : ¬ I ⊆ R := (Finset.mem_filter.mp hI).2
      rw [Finset.not_subset] at hnotR
      rcases hnotR with ⟨v, hvI, hvnotR⟩
      have hvU : v ∈ U := by
        simp only [R, residualPool, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hvnotR
        exact hvnotR
      exact ⟨v, hvI, hvU⟩
    have hhit_le_U : N_hit.card ≤ U.card := by
      by_cases hemp : N_hit = ∅
      · simp [hemp]
      · obtain ⟨I₀, hI₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
        obtain ⟨v₀, _, _⟩ := hhit_ex I₀ hI₀
        let g : Finset (Fin n) → Fin n := fun I =>
          if h : I ∈ N_hit then Classical.choose (hhit_ex I h) else v₀
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro I hI
          have hI' : I ∈ N_hit := Finset.mem_coe.mp hI
          simp only [g, hI', ↓reduceDIte, Finset.mem_coe]
          exact (Classical.choose_spec (hhit_ex I hI')).2
        · intro I₁ hI₁ I₂ hI₂ heq
          have hI₁' : I₁ ∈ N_hit := Finset.mem_coe.mp hI₁
          have hI₂' : I₂ ∈ N_hit := Finset.mem_coe.mp hI₂
          simp only [g, hI₁', hI₂', ↓reduceDIte] at heq
          by_contra hne
          have hv₁ : Classical.choose (hhit_ex I₁ hI₁') ∈ I₁ :=
            (Classical.choose_spec (hhit_ex I₁ hI₁')).1
          have hv₂ : Classical.choose (hhit_ex I₁ hI₁') ∈ I₂ :=
            heq ▸ (Classical.choose_spec (hhit_ex I₂ hI₂')).1
          exact Finset.disjoint_left.mp
            (hNdisj I₁ (Finset.mem_filter.mp hI₁').1 I₂ (Finset.mem_filter.mp hI₂').1 hne) hv₁ hv₂
    have hU_card : U.card = a * M.card := by
      rw [card_biUnion_disjoint hM.1.1]
      calc ∑ I ∈ M, I.card = ∑ _I ∈ M, a := Finset.sum_congr rfl fun I hI => hM.2 I hI
        _ = a * M.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  exact ⟨hchi_le, hchi_ub, hpack_le, hpack_ub⟩

/-- **Theorem 20 (Deterministic Edge-Sandwich Monotonicity and Lipschitz Bound on `ν_s`; Paper II Section `subsec:v6-sat-gnm`, line 1020).**
Whenever `G₁ ≤ G₂` on `Fin n`:
1. `χ(G₁) ≤ χ(G₂)`,
2. `ν_s(G₂) ≤ ν_s(G₁)` and `N_s(G₂) ≤ N_s(G₁)`, and
3. `ν_s(G₁) - ν_s(G₂) ≤ N_s(G₁) - N_s(G₂)` deterministically. -/
theorem edge_inclusion_packNum_lip_bound {n s : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (hle : G₁ ≤ G₂) :
    G₁.chromaticNumber ≤ G₂.chromaticNumber ∧
    packNum G₂ s ≤ packNum G₁ s ∧
    (indepSetsOfSize G₂ s).card ≤ (indepSetsOfSize G₁ s).card ∧
    packNum G₁ s - packNum G₂ s ≤
      (indepSetsOfSize G₁ s).card - (indepSetsOfSize G₂ s).card := by
  have hchi : G₁.chromaticNumber ≤ G₂.chromaticNumber := SimpleGraph.chromaticNumber_mono G₂ hle
  have hsub : indepSetsOfSize G₂ s ⊆ indepSetsOfSize G₁ s := by
    intro I hI
    rcases mem_indepSetsOfSize_iff.mp hI with ⟨hind₂, hcard⟩
    refine mem_indepSetsOfSize_iff.mpr ⟨fun u hu v hv hadj₁ => hind₂ u hu v hv (hle hadj₁), hcard⟩
  have hNle : (indepSetsOfSize G₂ s).card ≤ (indepSetsOfSize G₁ s).card :=
    Finset.card_le_card hsub
  have hpack_mono : packNum G₂ s ≤ packNum G₁ s := by
    unfold packNum
    obtain ⟨M₂, hM₂sub, hM₂disj, hM₂card⟩ := exists_max_hyperPack (indepSetsOfSize G₂ s)
    rw [← hM₂card]
    exact hyperPackNum_ge_card (hM₂sub.trans hsub) hM₂disj
  have hlip : packNum G₁ s - packNum G₂ s ≤
      (indepSetsOfSize G₁ s).card - (indepSetsOfSize G₂ s).card := by
    obtain ⟨M₁, hM₁sub, hM₁disj, hM₁card⟩ := exists_max_hyperPack (indepSetsOfSize G₁ s)
    let M_keep := M₁.filter (fun I => I ∈ indepSetsOfSize G₂ s)
    let M_lost := M₁.filter (fun I => I ∉ indepSetsOfSize G₂ s)
    have hsplit : M₁.card = M_keep.card + M_lost.card := by
      have hunion : M_keep ∪ M_lost = M₁ := by
        ext I; simp only [M_keep, M_lost, Finset.mem_union, Finset.mem_filter]
        by_cases h : I ∈ indepSetsOfSize G₂ s <;> simp [h]
      have hdisj_kl : Disjoint M_keep M_lost := by
        rw [Finset.disjoint_left]
        intro I h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← hunion, Finset.card_union_of_disjoint hdisj_kl]
    have hkeep_le : M_keep.card ≤ packNum G₂ s := by
      refine hyperPackNum_ge_card (fun I hI => (Finset.mem_filter.mp hI).2) ?_
      intro A hA B hB hne
      exact hM₁disj A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne
    have hlost_sub : M_lost ⊆ indepSetsOfSize G₁ s \ indepSetsOfSize G₂ s := by
      intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hIM₁, hnot₂⟩
      exact Finset.mem_sdiff.mpr ⟨hM₁sub hIM₁, hnot₂⟩
    have hlost_le : M_lost.card ≤ (indepSetsOfSize G₁ s).card - (indepSetsOfSize G₂ s).card := by
      have h1 := Finset.card_le_card hlost_sub
      rwa [Finset.card_sdiff_of_subset hsub] at h1
    have hM1p : M₁.card = packNum G₁ s := hM₁card
    omega
  exact ⟨hchi, hpack_mono, hNle, hlip⟩

/-- **Theorem 21 (Exact Algebraic Top-Layer Deficit Obstruction; Paper II Prop. `prop:jam-cond-top`, line 1738).**
For every finite graph `G : SimpleGraph (Fin n)` with `α(G) ≤ a` (`a ≥ 3`, `b = a - 1`, `d = a - 2`),
`b * d * χ(G) - d * (n - ν_a(G)) ≥ n - b * ν_b(G) - 2 * b * N_a(G) + d * ν_a(G)`
(the exact deterministic identity yielding Paper II's obstruction
`χ(G) - (n - ν_a)/b ≥ (1 - b ν_b / n) n / (bd) - (2 b N_a - d ν_a) / (bd)`). -/
theorem top_layer_deficit_obstruction_ineq {n a : ℕ} (G : SimpleGraph (Fin n))
    (ha : 3 ≤ a) (hα : indepNumBounded G a) :
    let b := a - 1
    let d := a - 2
    ((b : ℝ) * (d : ℝ)) * (G.chromaticNumber.toNat : ℝ) -
      (d : ℝ) * ((n : ℝ) - (packNum G a : ℝ)) ≥
    (n : ℝ) - (b : ℝ) * (packNum G b : ℝ) -
      2 * (b : ℝ) * ((indepSetsOfSize G a).card : ℝ) +
      (d : ℝ) * (packNum G a : ℝ) := by
  dsimp only
  set b := a - 1
  set d := a - 2
  have hlow := (jammed_chromatic_lower_bound G ha hα).1
  have hsand := (weightedTopTwo_sandwiched_by_packNum_and_Na G (show b < a by omega)).2
  have hnat : n ≤ d * G.chromaticNumber.toNat + packNum G b + 2 * (indepSetsOfSize G a).card := by
    have h1 : n ≤ d * G.chromaticNumber.toNat + weightedTopTwo G a b := hlow
    omega
  have hreal : (n : ℝ) ≤ (d : ℝ) * (G.chromaticNumber.toNat : ℝ) +
      (packNum G b : ℝ) + 2 * ((indepSetsOfSize G a).card : ℝ) := by
    exact_mod_cast hnat
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := by positivity
  have hbd : (b : ℝ) - (d : ℝ) = 1 := by
    have : b = d + 1 := by omega
    have hcast : (b : ℝ) = (d : ℝ) + 1 := by exact_mod_cast this
    linarith
  nlinarith

/-! ### Exact Finite `G(n, p)` & `G(n, m)` Conditioning Identities -/

private lemma card_internalPairsOfSet {n : ℕ} (I : Finset (Fin n)) :
    (internalPairsOfSet I).card = I.card.choose 2 := by
  have hbij : (internalPairsOfSet I).card = (I.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hep, hsub⟩
      have hnd : ¬ e.IsDiag := mem_edgePairs_iff.mp hep
      rw [Finset.mem_powersetCard]
      refine ⟨fun v hv => hsub v (Sym2.mem_toFinset.mp hv), ?_⟩
      rcases e with ⟨u, v⟩
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      simp [Sym2.toFinset_mk_eq, Finset.card_pair huv]
    · intro e₁ _ e₂ _ heq
      rcases e₁ with ⟨u₁, v₁⟩
      rcases e₂ with ⟨u₂, v₂⟩
      ext x
      have := Finset.ext_iff.mp heq x
      simpa [Sym2.mem_toFinset] using this
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTI, hcard2⟩
      rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv, hTeq⟩
      subst hTeq
      refine ⟨s(u, v), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_edgePairs_iff.mpr (by simpa [Sym2.mk_isDiag_iff] using huv), ?_⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with hw' | hw'
        · rw [hw']; exact hTI (Finset.mem_insert_self u {v})
        · rw [hw']; exact hTI (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      · simp [Sym2.toFinset_mk_eq]
  rw [hbij, Finset.card_powersetCard]

private lemma internalPairs_subset_edgePairs {n : ℕ} (M : Finset (Finset (Fin n))) :
    internalPairs M ⊆ edgePairs n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨I, _, heI⟩
  exact (Finset.mem_filter.mp heI).1

private lemma allIndep_iff_disjoint_internalPairs {n : ℕ} (M : Finset (Finset (Fin n)))
    (G : SimpleGraph (Fin n)) :
    allIndep M G ↔ Disjoint G.edgeFinset (internalPairs M) := by
  constructor
  · intro hind
    rw [Finset.disjoint_left]
    intro e heG heM
    rcases Finset.mem_biUnion.mp heM with ⟨I, hIM, heI⟩
    rcases Finset.mem_filter.mp heI with ⟨_, hsub⟩
    rcases e with ⟨u, v⟩
    have hadj : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using heG
    exact hind I hIM u (hsub u (Sym2.mem_mk_left u v)) v (hsub v (Sym2.mem_mk_right u v)) hadj
  · intro hdisj I hIM u hu v hv hadj
    have heG : s(u, v) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    have heM : s(u, v) ∈ internalPairs M := by
      refine Finset.mem_biUnion.mpr ⟨I, hIM, Finset.mem_filter.mpr
        ⟨mem_edgePairs_iff.mpr (by simpa using huv), ?_⟩⟩
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    exact Finset.disjoint_left.mp hdisj heG heM

/-- **Theorem 22 (Exact Internal-Pair Count and `G(n, p)` Probability of a Disjoint Independent Packing).**
For any pairwise vertex-disjoint family `M` of vertex subsets of `Fin n`:
1. `(internalPairs M).card = ∑ I ∈ M, I.card.choose 2`, and
2. `gnpProb n p (allIndep M) = (1 - p) ^ (∑ I ∈ M, I.card.choose 2)`. -/
theorem internalPairs_card_and_gnpProb_disjoint_family {n : ℕ} (p : ℝ)
    {M : Finset (Finset (Fin n))} (hM : isDisjointFamily M) :
    (internalPairs M).card = ∑ I ∈ M, I.card.choose 2 ∧
    gnpProb n p (allIndep M) = (1 - p) ^ (∑ I ∈ M, I.card.choose 2) := by
  have hcard : (internalPairs M).card = ∑ I ∈ M, I.card.choose 2 := by
    unfold internalPairs
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun I _ => card_internalPairsOfSet I
    · intro A hA B hB hne
      change Disjoint (internalPairsOfSet A) (internalPairsOfSet B)
      rw [Finset.disjoint_left]
      intro e heA heB
      rcases Finset.mem_filter.mp heA with ⟨_, hsubA⟩
      rcases Finset.mem_filter.mp heB with ⟨_, hsubB⟩
      rcases e with ⟨u, v⟩
      exact Finset.disjoint_left.mp (hM A hA B hB hne)
        (hsubA u (Sym2.mem_mk_left u v)) (hsubB u (Sym2.mem_mk_left u v))
  refine ⟨hcard, ?_⟩
  set B := internalPairs M
  have hBsub : B ⊆ edgePairs n := internalPairs_subset_edgePairs M
  set R := edgePairs n \ B
  have hRcard : R.card = n.choose 2 - B.card := by
    rw [Finset.card_sdiff_of_subset hBsub, card_edgePairs]
  have hB_le : B.card ≤ n.choose 2 := by
    rw [← card_edgePairs]; exact Finset.card_le_card hBsub
  have hsum_eq : gnpProb n p (allIndep M) =
      ∑ E ∈ R.powerset, p ^ E.card * (1 - p) ^ (n.choose 2 - E.card) := by
    unfold gnpProb
    refine Finset.sum_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_ ?_
    · intro G hG
      have hind := (Finset.mem_filter.mp hG).2
      have hdisj := (allIndep_iff_disjoint_internalPairs M G).mp hind
      rw [Finset.mem_powerset]
      intro e he
      exact Finset.mem_sdiff.mpr ⟨edgeFinset_subset_edgePairs G he,
        Finset.disjoint_left.mp hdisj he⟩
    · intro G₁ _ G₂ _ heq
      rw [← graphOfFinset_edgeFinset G₁, ← graphOfFinset_edgeFinset G₂, heq]
    · intro E hE
      have hER : E ⊆ R := Finset.mem_powerset.mp hE
      have hEep : E ⊆ edgePairs n := hER.trans Finset.sdiff_subset
      refine ⟨graphOfFinset E, ?_, edgeFinset_graphOfFinset hEep⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [allIndep_iff_disjoint_internalPairs, edgeFinset_graphOfFinset hEep, Finset.disjoint_left]
      intro e heE heB
      exact (Finset.mem_sdiff.mp (hER heE)).2 heB
    · intro G _; rfl
  rw [hsum_eq]
  have hfactor : ∑ E ∈ R.powerset, p ^ E.card * (1 - p) ^ (n.choose 2 - E.card) =
      (1 - p) ^ B.card * ∑ E ∈ R.powerset, p ^ E.card * (1 - p) ^ (R.card - E.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hEle : E.card ≤ R.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
    have hexp : n.choose 2 - E.card = B.card + (R.card - E.card) := by omega
    rw [hexp, pow_add]; ring
  rw [hfactor, powerset_bernoulli_sum R p, mul_one, hcard]

/-- **Theorem 23 (Exact Bayes Slice Equivalence `G(n, p) | {e(G) = m} = G(n, m)`).**
For every `0 < p < 1`, `m ≤ C(n, 2)`, and every finite graph event `F`,
`P_{G(n,p)}(F ∧ e(G) = m) / P_{G(n,p)}(e(G) = m) = P_{G(n,m)}(F)`. -/
theorem gnp_cond_slice_eq_gnm (n m : ℕ) (p : ℝ) (F : SimpleGraph (Fin n) → Prop)
    (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ n.choose 2) :
    gnpProb n p (fun G => F G ∧ G.edgeFinset.card = m) /
      gnpProb n p (fun G => G.edgeFinset.card = m) = gnmProb n m F := by
  have hnum : gnpProb n p (fun G => F G ∧ G.edgeFinset.card = m) =
      (((graphsWithEdges n m).filter F).card : ℝ) * (p ^ m * (1 - p) ^ (n.choose 2 - m)) := by
    unfold gnpProb
    trans (∑ G ∈ (graphsWithEdges n m).filter F, gnpWeight n p G)
    · exact Finset.sum_congr (by ext G; simp [graphsWithEdges, and_comm]) (fun _ _ => rfl)
    · have hconst : ∑ G ∈ (graphsWithEdges n m).filter F, gnpWeight n p G =
          ∑ _G ∈ (graphsWithEdges n m).filter F, (p ^ m * (1 - p) ^ (n.choose 2 - m)) := by
        refine Finset.sum_congr rfl fun G hG => ?_
        have hmG : G.edgeFinset.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
        unfold gnpWeight; rw [hmG]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hden := gnpProb_slice_eq n m p
  have h1p : 0 < 1 - p := by linarith
  have hpow_ne : p ^ m * (1 - p) ^ (n.choose 2 - m) ≠ 0 := ne_of_gt (by positivity)
  have hch_ne : ((n.choose 2).choose m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hm)
  rw [hnum, hden, gnmProb]
  field_simp [hpow_ne, hch_ne]

/-- **Theorem 24 (Exact `G(n, m)` Probability and Conditional Uniform Law Given a Disjoint Packing).**
For any pairwise disjoint family `M` of vertex subsets with `K = ∑ I ∈ M, C(|I|, 2)` and any
`m ≤ C(n, 2) - K`:
1. `P_{G(n,m)}(allIndep M) = C(C(n, 2) - K, m) / C(C(n, 2), m)`, and
2. For every event `F`, the conditional `G(n, m)` probability `P_{G(n,m)}(F | allIndep M)` equals
   the exact uniform average of `F` over `m`-edge graphs avoiding `internalPairs M`:
   `|{ G : e(G) = m ∧ allIndep M G ∧ F G }| / C(C(n, 2) - K, m)`. -/
theorem gnm_cond_disjoint_packing_exact {n m : ℕ}
    {M : Finset (Finset (Fin n))} (hM : isDisjointFamily M)
    (hm : m ≤ n.choose 2 - ∑ I ∈ M, I.card.choose 2) (F : SimpleGraph (Fin n) → Prop) :
    let K := ∑ I ∈ M, I.card.choose 2
    gnmProb n m (allIndep M) = ((n.choose 2 - K).choose m : ℝ) / ((n.choose 2).choose m : ℝ) ∧
    gnmCondProb n m (allIndep M) F =
      (((graphsWithEdges n m).filter (fun G => F G ∧ allIndep M G)).card : ℝ) /
      ((n.choose 2 - K).choose m : ℝ) := by
  dsimp only
  set K := ∑ I ∈ M, I.card.choose 2
  have hKcard : (internalPairs M).card = K :=
    (internalPairs_card_and_gnpProb_disjoint_family 0 hM).1
  have hBsub : internalPairs M ⊆ edgePairs n := internalPairs_subset_edgePairs M
  set R := edgePairs n \ internalPairs M
  have hRcard : R.card = n.choose 2 - K := by
    rw [Finset.card_sdiff_of_subset hBsub, card_edgePairs, hKcard]
  have hcard_all : ((graphsWithEdges n m).filter (allIndep M)).card = (n.choose 2 - K).choose m := by
    have hbij : ((graphsWithEdges n m).filter (allIndep M)).card = (R.powersetCard m).card := by
      refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
      · intro G hG
        rcases Finset.mem_filter.mp hG with ⟨hGm, hind⟩
        have hdisj := (allIndep_iff_disjoint_internalPairs M G).mp hind
        rw [Finset.mem_powersetCard]
        refine ⟨fun e he => Finset.mem_sdiff.mpr
          ⟨edgeFinset_subset_edgePairs G he, Finset.disjoint_left.mp hdisj he⟩,
          (Finset.mem_filter.mp hGm).2⟩
      · intro G₁ _ G₂ _ heq
        rw [← graphOfFinset_edgeFinset G₁, ← graphOfFinset_edgeFinset G₂, heq]
      · intro E hE
        rcases Finset.mem_powersetCard.mp hE with ⟨hER, hEm⟩
        have hEep : E ⊆ edgePairs n := hER.trans Finset.sdiff_subset
        refine ⟨graphOfFinset E, ?_, edgeFinset_graphOfFinset hEep⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [edgeFinset_graphOfFinset hEep, hEm]⟩, ?_⟩
        rw [allIndep_iff_disjoint_internalPairs, edgeFinset_graphOfFinset hEep, Finset.disjoint_left]
        intro e heE heB
        exact (Finset.mem_sdiff.mp (hER heE)).2 heB
    rw [hbij, Finset.card_powersetCard, hRcard]
  have hprob : gnmProb n m (allIndep M) =
      ((n.choose 2 - K).choose m : ℝ) / ((n.choose 2).choose m : ℝ) := by
    unfold gnmProb
    rw [hcard_all]
  refine ⟨hprob, ?_⟩
  have hmN : m ≤ n.choose 2 := le_trans hm (Nat.sub_le _ _)
  have hch_N : ((n.choose 2).choose m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hmN)
  have hch_RK : ((n.choose 2 - K).choose m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hm)
  unfold gnmCondProb
  rw [hprob, gnmProb]
  field_simp [hch_N, hch_RK]
  congr 2
  ext G; simp

/-- **Theorem 25 (Exact `G(n, m)` Top-Layer Total Probability Decomposition & Disjoint-Winner Slice Transfer).**
1. In `G(n, m)` (`m ≤ C(n, 2)`), for every event `F` and every size `a`, conditioning on the
   complete top `a`-layer `indepSetsOfSize G a = A₀` satisfies the exact law of total probability
   `P_{G(n,m)}(F) = ∑_{A₀} P_{G(n,m)}(topLayerEq a A₀) * P_{G(n,m)}(F | topLayerEq a A₀)`.
2. Given any finite pairwise-disjoint family of winning-packing events `{W_i}_{i ∈ winners}` covering
   an admissible event `E_ad` with uniform conditional failure bound `P_{G(n,p)}(W_i ∧ F) ≤ δ P_{G(n,p)}(W_i)`,
   transfer to the fixed-edge slice `G(n, m)` obeys
   `P_{G(n,m)}(F) ≤ P_{G(n,m)}(¬ E_ad) + δ / P_{G(n,p)}(e(G) = m)`. -/
theorem gnm_top_layer_total_probability_and_slice_transfer {ι : Type*} [DecidableEq ι]
    (n m a : ℕ) (p δ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ n.choose 2) (hδ : 0 ≤ δ)
    (F E_ad : SimpleGraph (Fin n) → Prop)
    (winners : Finset ι) (W : ι → SimpleGraph (Fin n) → Prop)
    (hdisj : ∀ i ∈ winners, ∀ j ∈ winners, i ≠ j → ∀ G, ¬ (W i G ∧ W j G))
    (hcov : ∀ G, E_ad G → ∃ i ∈ winners, W i G)
    (hcond_w : ∀ i ∈ winners,
      gnpProb n p (fun G => W i G ∧ F G) ≤ δ * gnpProb n p (W i)) :
    (gnmProb n m F =
      ∑ A₀ : Finset (Finset (Fin n)),
        gnmProb n m (topLayerEq a A₀) * gnmCondProb n m (topLayerEq a A₀) F) ∧
    (gnmProb n m F ≤
      gnmProb n m (fun G => ¬ E_ad G) + δ / gnpProb n p (fun G => G.edgeFinset.card = m)) := by
  have hch_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  constructor
  · -- Part 1: exact law of total probability over topLayerEq a A₀
    have hterm : ∀ A₀ : Finset (Finset (Fin n)),
        gnmProb n m (topLayerEq a A₀) * gnmCondProb n m (topLayerEq a A₀) F =
        gnmProb n m (fun G => F G ∧ topLayerEq a A₀ G) := by
      intro A₀
      unfold gnmCondProb
      by_cases h0 : gnmProb n m (topLayerEq a A₀) = 0
      · rw [h0, zero_mul]
        have hcard0 : ((graphsWithEdges n m).filter (topLayerEq a A₀)).card = 0 := by
          unfold gnmProb at h0
          have hnum0 : (((graphsWithEdges n m).filter (topLayerEq a A₀)).card : ℝ) = 0 :=
            (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hch_pos)
          exact_mod_cast hnum0
        have hsub0 : ((graphsWithEdges n m).filter (fun G => F G ∧ topLayerEq a A₀ G)).card = 0 := by
          have hle : ((graphsWithEdges n m).filter (fun G => F G ∧ topLayerEq a A₀ G)).card ≤
              ((graphsWithEdges n m).filter (topLayerEq a A₀)).card :=
            Finset.card_le_card fun G hG =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hG).1, (Finset.mem_filter.mp hG).2.2⟩
          omega
        unfold gnmProb
        symm
        rw [div_eq_zero_iff]
        left
        rw [Nat.cast_eq_zero, Finset.card_eq_zero]
        ext G
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hGm _ hTop
        have hmem : G ∈ (graphsWithEdges n m).filter (topLayerEq a A₀) :=
          Finset.mem_filter.mpr ⟨hGm, hTop⟩
        rw [Finset.card_eq_zero.mp hcard0] at hmem
        exact Finset.notMem_empty G hmem
      · exact mul_div_cancel₀ _ h0
    simp_rw [hterm]
    unfold gnmProb
    rw [← Finset.sum_div]
    congr 1
    have hnat : ((graphsWithEdges n m).filter F).card =
        ∑ A₀ : Finset (Finset (Fin n)),
          ((graphsWithEdges n m).filter (fun G => F G ∧ topLayerEq a A₀ G)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun G : SimpleGraph (Fin n) => indepSetsOfSize G a)
        (s := (graphsWithEdges n m).filter F) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun A₀ _ => congrArg Finset.card ?_
      ext G
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp [topLayerEq, and_assoc]
    have hcast : (((graphsWithEdges n m).filter F).card : ℝ) =
        ∑ A₀ : Finset (Finset (Fin n)),
          (((graphsWithEdges n m).filter (fun G => F G ∧ topLayerEq a A₀ G)).card : ℝ) := by
      rw [hnat]; push_cast; rfl
    rw [hcast]
    refine Finset.sum_congr rfl fun A₀ _ => congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card ?_)
    ext G; simp
  · -- Part 2: disjoint-winner conditioning + G(n, p) → G(n, m) slice transfer
    have hp0' : 0 ≤ p := le_of_lt hp0
    have hp1' : p ≤ 1 := le_of_lt hp1
    have hpt_disj : ∀ G : SimpleGraph (Fin n),
        (∑ i ∈ winners, (if W i G then (1 : ℝ) else 0)) ≤ 1 := by
      intro G
      by_cases hex : ∃ i ∈ winners, W i G
      · rcases hex with ⟨i₀, hi₀, hWi₀⟩
        have hsum_eq : ∑ i ∈ winners, (if W i G then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp [hWi₀]
          · intro i hi hne
            have hnot : ¬ W i G := fun hWi => hdisj i hi i₀ hi₀ hne G ⟨hWi, hWi₀⟩
            simp [hnot]
          · intro hnot; exact absurd hi₀ hnot
        linarith
      · have hzero : ∑ i ∈ winners, (if W i G then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hnot : ¬ W i G := fun hWi => hex ⟨i, hi, hWi⟩
            simp [hnot]
        linarith
    have hgnp_ind : ∀ E : SimpleGraph (Fin n) → Prop,
        gnpProb n p E = ∑ G : SimpleGraph (Fin n), gnpWeight n p G * (if E G then 1 else 0) := by
      intro E; unfold gnpProb; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun G _ => by by_cases h : E G <;> simp [h]
    have hcond : gnpProb n p (fun G => E_ad G ∧ F G) ≤ δ := by
      have h1 : gnpProb n p (fun G => E_ad G ∧ F G) ≤
          ∑ i ∈ winners, gnpProb n p (fun G => W i G ∧ F G) := by
        simp_rw [hgnp_ind]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun G _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (gnpWeight_nonneg hp0' hp1' G)
        by_cases hEF : E_ad G ∧ F G
        · rcases hcov G hEF.1 with ⟨i₀, hi₀, hWi₀⟩
          have hsingle := Finset.single_le_sum
            (f := fun i => @ite ℝ (W i G ∧ F G) (Classical.propDecidable _) 1 0)
            (fun i _ => by split_ifs <;> norm_num) hi₀
          simpa [hEF, hWi₀, hEF.2] using hsingle
        · simp only [hEF, ↓reduceIte]
          exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      have h2 : ∑ i ∈ winners, gnpProb n p (fun G => W i G ∧ F G) ≤
          δ * ∑ i ∈ winners, gnpProb n p (W i) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => hcond_w i hi
      have h3 : ∑ i ∈ winners, gnpProb n p (W i) ≤ 1 := by
        calc ∑ i ∈ winners, gnpProb n p (W i)
            = ∑ G : SimpleGraph (Fin n),
                gnpWeight n p G * ∑ i ∈ winners, (if W i G then (1 : ℝ) else 0) := by
              simp_rw [hgnp_ind]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun G _ => by rw [← Finset.mul_sum]
          _ ≤ ∑ G : SimpleGraph (Fin n), gnpWeight n p G * 1 :=
              Finset.sum_le_sum fun G _ =>
                mul_le_mul_of_nonneg_left (hpt_disj G) (gnpWeight_nonneg hp0' hp1' G)
          _ = gnpProb n p (fun _ => True) := by rw [hgnp_ind]; simp
          _ = 1 := gnpProb_univ n p
      calc gnpProb n p (fun G => E_ad G ∧ F G)
          ≤ ∑ i ∈ winners, gnpProb n p (fun G => W i G ∧ F G) := h1
        _ ≤ δ * ∑ i ∈ winners, gnpProb n p (W i) := h2
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h3 hδ
        _ = δ := mul_one δ
    have hslice_le : gnmProb n m (fun G => E_ad G ∧ F G) ≤
        gnpProb n p (fun G => E_ad G ∧ F G) / gnpProb n p (fun G => G.edgeFinset.card = m) := by
      rw [← gnp_cond_slice_eq_gnm n m p (fun G => E_ad G ∧ F G) hp0 hp1 hm]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (gnpProb_slice_pos hp0 hp1 hm))
      rw [hgnp_ind, hgnp_ind]
      refine Finset.sum_le_sum fun G _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (gnpWeight_nonneg hp0' hp1' G)
      by_cases h2 : E_ad G ∧ F G
      · split_ifs <;> norm_num
      · simp [h2]
    have hunion : gnmProb n m F ≤
        gnmProb n m (fun G => ¬ E_ad G) + gnmProb n m (fun G => E_ad G ∧ F G) := by
      unfold gnmProb
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hch_pos)
      have hsub : ((graphsWithEdges n m).filter F).card ≤
          ((graphsWithEdges n m).filter (fun G => ¬ E_ad G)).card +
          ((graphsWithEdges n m).filter (fun G => E_ad G ∧ F G)).card := by
        calc ((graphsWithEdges n m).filter F).card
            ≤ (((graphsWithEdges n m).filter (fun G => ¬ E_ad G)) ∪
                ((graphsWithEdges n m).filter (fun G => E_ad G ∧ F G))).card := by
              refine Finset.card_le_card fun G hG => ?_
              rcases Finset.mem_filter.mp hG with ⟨hGm, hFG⟩
              by_cases had : E_ad G
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hGm, had, hFG⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hGm, had⟩)
          _ ≤ _ := Finset.card_union_le _ _
      have hcast : (((graphsWithEdges n m).filter F).card : ℝ) ≤
          (((graphsWithEdges n m).filter (fun G => ¬ E_ad G)).card : ℝ) +
          (((graphsWithEdges n m).filter (fun G => E_ad G ∧ F G)).card : ℝ) := by
        exact_mod_cast hsub
      refine le_trans hcast (le_of_eq ?_)
      congr 1 <;> (apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card; ext G; simp)
    have hdiv : gnpProb n p (fun G => E_ad G ∧ F G) /
          gnpProb n p (fun G => G.edgeFinset.card = m) ≤
        δ / gnpProb n p (fun G => G.edgeFinset.card = m) :=
      div_le_div_of_nonneg_right hcond (le_of_lt (gnpProb_slice_pos hp0 hp1 hm))
    linarith

end Paper2.JammedAndFractionalCore
