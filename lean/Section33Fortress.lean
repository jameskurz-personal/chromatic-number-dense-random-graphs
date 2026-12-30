module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-!
# Finite Graph-Level Core Interfaces for `CHI_V7` Section 33

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Kernel-verified finite graph-level probability and combinatorial core theorems over genuine
`SimpleGraph (Fin n)` and Mathlib's `G.chromaticNumber`:
1. Exact binomial / falling-factorial cancellation identity (`binomial_insertion_identity`) and
   elementary rational ratio monotonicity (`elementary_saddle_ratio_bounds`). No clipped
   partition-function weight `w_M` or `L^C k` surcharge is defined here.
2. Finite product-space Harris / FKG inequality (`powerset_fkg_increasing`,
   `harris_weighted_exception_le`, `conditional_harris_factoring`, `harris_denominator_recovery`)
   under arbitrary forced-absent pair sets `B` (assuming concrete `hprob`/`hgood` bounds externally).
3. Continuous and discrete antitone tail conditioning inequalities
   (`antitone_interval_conditioning_le`, `decreasing_interval_conditioning`).
4. Deterministic two-denominator differentiation bridge (`two_denom_differentiation_bridge`)
   and normalized second-moment Markov bridge to `G.chromaticNumber`
   (`normalized_moment_to_chromatic_upper`, assuming `hL2`, `hU`, and `hY_chi` externally).
5. Finite set-intersection cardinality inclusion (`finite_planting_cardinality_inclusion`,
   `finite_planting_cardinality_inclusion_matchings`; pure subset/cardinality, no Cauchy–Schwarz
   or random planting law).
6. Exact `G(n, p) → G(n, m)` slice transfer (`gnp_to_gnm_slice_transfer`,
   `gnp_to_gnm_slice_transfer_div`), finite disjoint-winner law of total probability
   (`gnpProb_disjoint_winners_conditioning`), and winner-conditioned slice chromatic bridge
   (`winner_conditioned_slice_chromatic_bridge`).

**Scope boundary:** All Section 33 asymptotic estimates (`lem:v7-forced-blocks`,
`lem:v7-plant-pin`, `lem:v7-field-removal`, `lem:v7-embed`), clipped weights `w_M`, and concrete
first/second moment evaluations remain paper-only and are NOT formalized here.
-/

@[expose] public section

namespace ChiGnp.Section33Fortress

open Finset
open scoped BigOperators Classical

/-! ## 0. Exact Finite Graph Laws `G(n, p)` and `G(n, m)` on `SimpleGraph (Fin n)` -/

/-- All non-diagonal unordered vertex pairs in `Fin n` (edges of `K_n`). -/
noncomputable def edgePairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

theorem mem_edgePairs_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ edgePairs n ↔ ¬ e.IsDiag := by
  simp [edgePairs]

theorem edgeFinset_subset_edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset ⊆ edgePairs n := by
  intro e he
  exact mem_edgePairs_iff.mpr (G.not_isDiag_of_mem_edgeFinset he)

theorem card_edgePairs (n : ℕ) : (edgePairs n).card = n.choose 2 := by
  simpa [edgePairs] using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

theorem card_edgeFinset_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card ≤ n.choose 2 := by
  simpa using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))

/-- Construct a `SimpleGraph (Fin n)` from a `Finset` of unordered pairs. -/
def graphOfFinset {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

theorem edgeFinset_graphOfFinset {n : ℕ} {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) :
    (graphOfFinset E).edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, graphOfFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Finset.mem_coe]
  exact ⟨fun h => h.1, fun he => ⟨he, mem_edgePairs_iff.mp (hE he)⟩⟩

theorem graphOfFinset_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphOfFinset G.edgeFinset = G := by
  simp [graphOfFinset, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

theorem graphOfFinset_mono {n : ℕ} {E₁ E₂ : Finset (Sym2 (Fin n))}
    (hE₁ : E₁ ⊆ edgePairs n) (hE₂ : E₂ ⊆ edgePairs n) (h : E₁ ⊆ E₂) :
    graphOfFinset E₁ ≤ graphOfFinset E₂ := by
  rw [← SimpleGraph.edgeFinset_subset_edgeFinset, edgeFinset_graphOfFinset hE₁,
    edgeFinset_graphOfFinset hE₂]
  exact h

/-- Equivalence between `SimpleGraph (Fin n)` and subsets of `edgePairs n`. -/
noncomputable def simpleGraphEquivPowerset (n : ℕ) :
    SimpleGraph (Fin n) ≃ {E : Finset (Sym2 (Fin n)) // E ∈ (edgePairs n).powerset} where
  toFun G := ⟨G.edgeFinset, Finset.mem_powerset.mpr (edgeFinset_subset_edgePairs G)⟩
  invFun E := graphOfFinset E.1
  left_inv G := graphOfFinset_edgeFinset G
  right_inv E := Subtype.ext (edgeFinset_graphOfFinset (Finset.mem_powerset.mp E.2))

theorem sum_simpleGraph_eq_sum_powerset {n : ℕ} (f : SimpleGraph (Fin n) → ℝ) :
    ∑ G : SimpleGraph (Fin n), f G =
      ∑ E ∈ (edgePairs n).powerset, f (graphOfFinset E) := by
  rw [← Finset.sum_attach (edgePairs n).powerset]
  refine Fintype.sum_equiv (simpleGraphEquivPowerset n) _ _ fun G => ?_
  simp [simpleGraphEquivPowerset, graphOfFinset_edgeFinset]

noncomputable def gnpWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)

noncomputable def gnpProb (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter E, gnpWeight n p G

noncomputable def gnpExp (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), gnpWeight n p G * f G

noncomputable def graphsWithEdges (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => G.edgeFinset.card = m)

noncomputable def gnmProb (n m : ℕ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  (((graphsWithEdges n m).filter E).card : ℝ) / ((n.choose 2).choose m : ℝ)

def isIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- A vertex-disjoint family (matching) of vertex subsets of `Fin n`. -/
def isDisjointFamily {n : ℕ} (M : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

/-- All blocks of `M` are independent sets in `G`. -/
def isAvailableMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n))) : Prop :=
  isDisjointFamily M ∧ ∀ S ∈ M, isIndepSet G S

/-- Available independent-set matchings in `G` drawn from a candidate family `cand`. -/
noncomputable def availableMatchings {n : ℕ} (G : SimpleGraph (Fin n))
    (cand : Finset (Finset (Finset (Fin n)))) : Finset (Finset (Finset (Fin n))) :=
  cand.filter (fun M => isAvailableMatching G M)

/-- Residual vertex pool `V_M = [n] \ ⋃ M`. -/
def residualPool {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ \ M.biUnion id

/-- Monotonicity with respect to edge inclusion `G₁ ≤ G₂`. -/
def isEdgeIncreasing {n : ℕ} (f : SimpleGraph (Fin n) → ℝ) : Prop :=
  ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → f G₁ ≤ f G₂

def isEdgeDecreasingEvent {n : ℕ} (E : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → E G₂ → E G₁

/-- Product law `G(n, p)` conditioned on a forced-absent pair set `B`. -/
def avoidsPairs {n : ℕ} (B : Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ e ∈ B, e ∉ G.edgeFinset

noncomputable def condAbsentExp (n : ℕ) (p : ℝ) (B : Finset (Sym2 (Fin n)))
    (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  (∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (avoidsPairs B),
    gnpWeight n p G * f G) /
  gnpProb n p (avoidsPairs B)

noncomputable def condAbsentProb (n : ℕ) (p : ℝ) (B : Finset (Sym2 (Fin n)))
    (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  condAbsentExp n p B (fun G => if E G then 1 else 0)

theorem gnpWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : SimpleGraph (Fin n)) :
    0 ≤ gnpWeight n p G := by
  unfold gnpWeight
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

theorem gnpProb_eq_exp_ind {n : ℕ} {p : ℝ} (E : SimpleGraph (Fin n) → Prop) :
    gnpProb n p E = gnpExp n p (fun G => if E G then 1 else 0) := by
  unfold gnpProb gnpExp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases hE : E G <;> simp [hE]

/-! ## 1. Powerset Bernoulli Measure & Finite Product-Space Harris / FKG Inequality -/

/-- Bernoulli product weight `p^|T| * (1 - p)^(|S| - |T|)` on subsets `T ⊆ S`. -/
def bernoulliWeight {α : Type*} (S : Finset α) (p : ℝ) (T : Finset α) : ℝ :=
  p ^ T.card * (1 - p) ^ (S.card - T.card)

/-- Expectation over `S.powerset` under `bernoulliWeight S p`. -/
def powersetExp {α : Type*} (S : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, bernoulliWeight S p T * f T

theorem bernoulliWeight_nonneg {α : Type*} (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset α) :
    0 ≤ bernoulliWeight S p T := by
  unfold bernoulliWeight
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

theorem powersetExp_mono {α : Type*} (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset α → ℝ}
    (hfg : ∀ T ∈ S.powerset, f T ≤ g T) :
    powersetExp S p f ≤ powersetExp S p g := by
  unfold powersetExp
  refine Finset.sum_le_sum fun T hT => ?_
  exact mul_le_mul_of_nonneg_left (hfg T hT) (bernoulliWeight_nonneg S hp0 hp1 T)

theorem powersetExp_insert {α : Type*} [DecidableEq α] {a : α} {S : Finset α} (ha : a ∉ S)
    (p : ℝ) (f : Finset α → ℝ) :
    powersetExp (insert a S) p f =
      (1 - p) * powersetExp S p f + p * powersetExp S p (fun T => f (insert a T)) := by
  unfold powersetExp
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hTle : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        have hcard : (insert a S).card - T.card = (S.card - T.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]; omega
        unfold bernoulliWeight
        rw [hcard, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        have hcard1 : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem haT
        have hcard2 : (insert a S).card - (insert a T).card = S.card - T.card := by
          rw [Finset.card_insert_of_notMem ha, hcard1]; omega
        unfold bernoulliWeight
        rw [hcard2, hcard1, pow_succ]
        ring
    · intro T₁ hT₁ T₂ hT₂ hEq
      have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
      have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
      have h' := congrArg (fun U => U.erase a) hEq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h'
  · rw [Finset.disjoint_left]
    intro T hT hImg
    rcases Finset.mem_image.mp hImg with ⟨T', _, rfl⟩
    exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))

theorem powersetExp_const_one {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ) :
    powersetExp S p (fun _ => 1) = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    simp [powersetExp, bernoulliWeight]
  | @insert a S ha ih =>
    rw [powersetExp_insert ha, ih]
    ring

/-- **Finite Boolean-Cube Harris / FKG Inequality.**
For any finite ground set `S`, `p ∈ [0, 1]`, and any two `⊆`-monotone functions `f, g : Finset α → ℝ`
on `S.powerset`, `E[f * g] ≥ E[f] * E[g]`. Proved by elementary coordinate induction on `S`. -/
theorem powerset_fkg_increasing {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset α → ℝ}
    (hf : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → f T₁ ≤ f T₂)
    (hg : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → g T₁ ≤ g T₂) :
    powersetExp S p f * powersetExp S p g ≤ powersetExp S p (fun T => f T * g T) := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    simp [powersetExp, bernoulliWeight]
  | @insert a S ha ih =>
    rw [powersetExp_insert ha, powersetExp_insert ha, powersetExp_insert ha]
    have hsub : ∀ T ∈ S.powerset, T ∈ (insert a S).powerset := fun T hT =>
      Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans (Finset.subset_insert a S))
    have hins : ∀ T ∈ S.powerset, insert a T ∈ (insert a S).powerset := fun T hT =>
      Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hT))
    have ih₀ : powersetExp S p f * powersetExp S p g ≤
        powersetExp S p (fun T => f T * g T) :=
      ih (fun T₁ h₁ T₂ h₂ hle => hf T₁ (hsub T₁ h₁) T₂ (hsub T₂ h₂) hle)
         (fun T₁ h₁ T₂ h₂ hle => hg T₁ (hsub T₁ h₁) T₂ (hsub T₂ h₂) hle)
    have ih₁ : powersetExp S p (fun T => f (insert a T)) *
          powersetExp S p (fun T => g (insert a T)) ≤
        powersetExp S p (fun T => f (insert a T) * g (insert a T)) :=
      ih (fun T₁ h₁ T₂ h₂ hle =>
            hf _ (hins T₁ h₁) _ (hins T₂ h₂) (Finset.insert_subset_insert a hle))
         (fun T₁ h₁ T₂ h₂ hle =>
            hg _ (hins T₁ h₁) _ (hins T₂ h₂) (Finset.insert_subset_insert a hle))
    have hf_inc : powersetExp S p f ≤ powersetExp S p (fun T => f (insert a T)) :=
      powersetExp_mono S hp0 hp1 fun T hT =>
        hf T (hsub T hT) (insert a T) (hins T hT) (Finset.subset_insert a T)
    have hg_inc : powersetExp S p g ≤ powersetExp S p (fun T => g (insert a T)) :=
      powersetExp_mono S hp0 hp1 fun T hT =>
        hg T (hsub T hT) (insert a T) (hins T hT) (Finset.subset_insert a T)
    set f₀ := powersetExp S p f
    set f₁ := powersetExp S p (fun T => f (insert a T))
    set g₀ := powersetExp S p g
    set g₁ := powersetExp S p (fun T => g (insert a T))
    have h1p : 0 ≤ 1 - p := by linarith
    have hprod : 0 ≤ p * (1 - p) * (f₁ - f₀) * (g₁ - g₀) := by
      have hf' : 0 ≤ f₁ - f₀ := sub_nonneg.mpr hf_inc
      have hg' : 0 ≤ g₁ - g₀ := sub_nonneg.mpr hg_inc
      positivity
    have hkey : ((1 - p) * f₀ + p * f₁) * ((1 - p) * g₀ + p * g₁) ≤
        (1 - p) * (f₀ * g₀) + p * (f₁ * g₁) := by
      linarith [show (1 - p) * (f₀ * g₀) + p * (f₁ * g₁) -
          ((1 - p) * f₀ + p * f₁) * ((1 - p) * g₀ + p * g₁) =
          p * (1 - p) * (f₁ - f₀) * (g₁ - g₀) by ring]
    have hcomb : (1 - p) * (f₀ * g₀) + p * (f₁ * g₁) ≤
        (1 - p) * powersetExp S p (fun T => f T * g T) +
        p * powersetExp S p (fun T => f (insert a T) * g (insert a T)) :=
      add_le_add (mul_le_mul_of_nonneg_left ih₀ h1p) (mul_le_mul_of_nonneg_left ih₁ hp0)
    exact le_trans hkey hcomb

theorem gnpExp_eq_powersetExp {n : ℕ} (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p f = powersetExp (edgePairs n) p (fun E => f (graphOfFinset E)) := by
  unfold gnpExp powersetExp
  rw [sum_simpleGraph_eq_sum_powerset]
  refine Finset.sum_congr rfl fun E hE => ?_
  have hsub : E ⊆ edgePairs n := Finset.mem_powerset.mp hE
  unfold gnpWeight bernoulliWeight
  rw [edgeFinset_graphOfFinset hsub, card_edgePairs]

theorem gnpProb_univ (n : ℕ) (p : ℝ) :
    gnpProb n p (fun _ => True) = 1 := by
  rw [gnpProb_eq_exp_ind]
  simpa using (gnpExp_eq_powersetExp p (fun _ : SimpleGraph (Fin n) => (1 : ℝ))).trans
    (powersetExp_const_one (edgePairs n) p)

/-! ### Conditional-on-Absent-Pairs Reduction to `powersetExp (edgePairs n \ B)` -/

theorem sum_avoidsPairs_eq_powerset {n : ℕ} (p : ℝ) (B : Finset (Sym2 (Fin n)))
    (f : SimpleGraph (Fin n) → ℝ) :
    ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (avoidsPairs B),
        gnpWeight n p G * f G =
      (1 - p) ^ ((edgePairs n).card - (edgePairs n \ B).card) *
        powersetExp (edgePairs n \ B) p (fun E => f (graphOfFinset E)) := by
  rw [Finset.sum_filter, sum_simpleGraph_eq_sum_powerset]
  have hsub_sdiff : (edgePairs n \ B).powerset ⊆ (edgePairs n).powerset :=
    Finset.powerset_mono.mpr Finset.sdiff_subset
  rw [← Finset.sum_subset hsub_sdiff]
  · rw [powersetExp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hEU : E ⊆ edgePairs n \ B := Finset.mem_powerset.mp hE
    have hEep : E ⊆ edgePairs n := hEU.trans Finset.sdiff_subset
    have hav : avoidsPairs B (graphOfFinset E) := by
      intro e heB heG
      rw [edgeFinset_graphOfFinset hEep] at heG
      exact (Finset.mem_sdiff.mp (hEU heG)).2 heB
    simp only [hav, ↓reduceIte]
    unfold gnpWeight bernoulliWeight
    rw [edgeFinset_graphOfFinset hEep, ← card_edgePairs n]
    have hcardE : E.card ≤ (edgePairs n \ B).card := Finset.card_le_card hEU
    have hcardU : (edgePairs n \ B).card ≤ (edgePairs n).card :=
      Finset.card_le_card Finset.sdiff_subset
    have hexp : (edgePairs n).card - E.card =
        ((edgePairs n).card - (edgePairs n \ B).card) + ((edgePairs n \ B).card - E.card) := by
      omega
    rw [hexp, pow_add]
    ring
  · intro E hE hnot
    have hEep : E ⊆ edgePairs n := Finset.mem_powerset.mp hE
    have hnotav : ¬ avoidsPairs B (graphOfFinset E) := by
      intro hav
      apply hnot
      rw [Finset.mem_powerset]
      intro e heE
      refine Finset.mem_sdiff.mpr ⟨hEep heE, ?_⟩
      intro heB
      exact hav e heB (by rwa [edgeFinset_graphOfFinset hEep])
    simp [hnotav]

theorem gnpProb_avoidsPairs_eq {n : ℕ} (p : ℝ) (B : Finset (Sym2 (Fin n))) :
    gnpProb n p (avoidsPairs B) =
      (1 - p) ^ ((edgePairs n).card - (edgePairs n \ B).card) := by
  have h := sum_avoidsPairs_eq_powerset p B (fun _ => (1 : ℝ))
  rw [powersetExp_const_one, mul_one] at h
  unfold gnpProb
  simpa using h

theorem condAbsentExp_eq_powersetExp {n : ℕ} {p : ℝ} (hp1 : p < 1)
    (B : Finset (Sym2 (Fin n))) (f : SimpleGraph (Fin n) → ℝ) :
    condAbsentExp n p B f =
      powersetExp (edgePairs n \ B) p (fun E => f (graphOfFinset E)) := by
  unfold condAbsentExp
  rw [sum_avoidsPairs_eq_powerset, gnpProb_avoidsPairs_eq]
  have hpos : 0 < (1 - p) ^ ((edgePairs n).card - (edgePairs n \ B).card) := by
    have : 0 < 1 - p := by linarith
    positivity
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

/-! ## 2. Exact Binomial Insertion Identity & Elementary Saddle Ratio Bounds -/

/-- Exact residue sampling factor `Q_i(v) = (v)_i / (n)_i`. -/
noncomputable def fallingFactorQ (n v i : ℕ) : ℝ :=
  (Nat.descFactorial v i : ℝ) / (Nat.descFactorial n i : ℝ)

/-- Exact first-moment independent-set mean `μ_i = C(n, i) * (1 - p)^{C(i, 2)}`. -/
noncomputable def indepMean (n i : ℕ) (p : ℝ) : ℝ :=
  (n.choose i : ℝ) * (1 - p) ^ (i.choose 2)

/-- **Exact Binomial Insertion Cancellation Identity (algebraic sub-step).**
For every `i ≤ v ≤ n` and `p < 1`, `(μ_i * Q_i(v))⁻¹ * C(v, i) * (1 - p)^{C(i, 2)} = 1`.
No clipped partition-function weight `w_M`, residual cutoff, or `L^C k` surcharge from
`eq:v7-smallpool-insert` is defined here. -/
theorem binomial_insertion_identity (n v i : ℕ) (p : ℝ)
    (hiv : i ≤ v) (hvn : v ≤ n) (hp : p < 1) :
    (indepMean n i p * fallingFactorQ n v i)⁻¹ *
      ((v.choose i : ℝ) * (1 - p) ^ (i.choose 2)) = 1 := by
  unfold indepMean fallingFactorQ
  have hin : i ≤ n := le_trans hiv hvn
  have hdn : (Nat.descFactorial n i : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr hin)
  have hdv : (Nat.descFactorial v i : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr hiv)
  have hfac : (Nat.factorial i : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero i
  have hq : (1 - p) ^ (i.choose 2) ≠ 0 := by
    have : 0 < 1 - p := by linarith
    exact ne_of_gt (pow_pos this _)
  have hcn : (Nat.descFactorial n i : ℝ) = (Nat.factorial i : ℝ) * (n.choose i : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n i
  have hcv : (Nat.descFactorial v i : ℝ) = (Nat.factorial i : ℝ) * (v.choose i : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose v i
  have hchoose_n : (n.choose i : ℝ) = (Nat.descFactorial n i : ℝ) / (Nat.factorial i : ℝ) :=
    eq_div_of_mul_eq hfac (by linarith)
  have hchoose_v : (v.choose i : ℝ) = (Nat.descFactorial v i : ℝ) / (Nat.factorial i : ℝ) :=
    eq_div_of_mul_eq hfac (by linarith)
  rw [hchoose_n, hchoose_v]
  field_simp [hdn, hdv, hfac, hq]

/-- **Elementary Monotonicity Ratio Bounds (`h = f + 1` and `r = f + 2`, free parameters).**
Pure rational monotonicity bounds `f/(f+1) ≤ 1`, `f²/((f+1)(f+2)) ≤ 1`, and `theta_min ≤ theta`;
no clipped saddle weight `w_M` is defined here. -/
theorem elementary_saddle_ratio_bounds (f : ℕ) (q theta_min theta : ℝ)
    (hf : 1 ≤ f) (hq0 : 0 < q) (_hq1 : q < 1) (ht0 : 0 < theta_min) (ht : theta_min ≤ theta) :
    ((f : ℝ) / ((f + 1 : ℕ) : ℝ)) * (q / theta) ≤ q / theta_min ∧
    (((f : ℝ) ^ 2) / (((f + 1 : ℕ) : ℝ) * ((f + 2 : ℕ) : ℝ))) * (q ^ 3 / theta ^ 2) ≤
      q ^ 3 / theta_min ^ 2 := by
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hf
  have ht_pos : 0 < theta := lt_of_lt_of_le ht0 ht
  constructor
  · have h1 : (f : ℝ) / ((f + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.le_succ f
    have h2 : q / theta ≤ q / theta_min := div_le_div_of_nonneg_left (le_of_lt hq0) ht0 ht
    calc ((f : ℝ) / ((f + 1 : ℕ) : ℝ)) * (q / theta)
        ≤ 1 * (q / theta_min) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = q / theta_min := one_mul _
  · have h1 : (f : ℝ) ^ 2 / (((f + 1 : ℕ) : ℝ) * ((f + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have ha : (f : ℝ) ≤ ((f + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ f
      have hb : (f : ℝ) ≤ ((f + 2 : ℕ) : ℝ) := by exact_mod_cast (show f ≤ f + 2 by omega)
      nlinarith
    have hsq : theta_min ^ 2 ≤ theta ^ 2 := by nlinarith
    have h2 : q ^ 3 / theta ^ 2 ≤ q ^ 3 / theta_min ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    calc ((f : ℝ) ^ 2 / (((f + 1 : ℕ) : ℝ) * ((f + 2 : ℕ) : ℝ))) * (q ^ 3 / theta ^ 2)
        ≤ 1 * (q ^ 3 / theta_min ^ 2) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = q ^ 3 / theta_min ^ 2 := one_mul _

/-! ## 3. Interfaces 2 & 4: Graph-Level Harris / FKG Weighted Exception Bounds -/

/-- **Unconditional Finite Graph-Level Harris Weighted Exception Bound on `G(n, p)`.**
For any edge-increasing weight `W` and any edge-decreasing bad event `E_bad` on `SimpleGraph (Fin n)`,
`E[W * 1_{E_bad}] ≤ P(E_bad) * E[W]`, eliminating any `‖W‖_∞ * P(E_bad)` blowup. -/
theorem harris_weighted_exception_le (n : ℕ) (p : ℝ)
    (W : SimpleGraph (Fin n) → ℝ) (E_bad : SimpleGraph (Fin n) → Prop)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hW_inc : isEdgeIncreasing W) (hE_dec : isEdgeDecreasingEvent E_bad) :
    gnpExp n p (fun G => if E_bad G then W G else 0) ≤
      gnpProb n p E_bad * gnpExp n p W := by
  rw [gnpProb_eq_exp_ind, gnpExp_eq_powersetExp, gnpExp_eq_powersetExp, gnpExp_eq_powersetExp]
  have hf : ∀ T₁ ∈ (edgePairs n).powerset, ∀ T₂ ∈ (edgePairs n).powerset, T₁ ⊆ T₂ →
      W (graphOfFinset T₁) ≤ W (graphOfFinset T₂) := by
    intro T₁ h₁ T₂ h₂ hle
    exact hW_inc _ _ (graphOfFinset_mono (Finset.mem_powerset.mp h₁)
      (Finset.mem_powerset.mp h₂) hle)
  have hg : ∀ T₁ ∈ (edgePairs n).powerset, ∀ T₂ ∈ (edgePairs n).powerset, T₁ ⊆ T₂ →
      (-(if E_bad (graphOfFinset T₁) then (1 : ℝ) else 0)) ≤
      (-(if E_bad (graphOfFinset T₂) then (1 : ℝ) else 0)) := by
    intro T₁ h₁ T₂ h₂ hle
    have hG := graphOfFinset_mono (Finset.mem_powerset.mp h₁) (Finset.mem_powerset.mp h₂) hle
    by_cases h2 : E_bad (graphOfFinset T₂)
    · have h1 := hE_dec _ _ hG h2
      simp [h1, h2]
    · by_cases h1 : E_bad (graphOfFinset T₁) <;> simp [h1, h2]
  have hFKG := powerset_fkg_increasing (edgePairs n) hp0 hp1 hf hg
  have hneg1 : powersetExp (edgePairs n) p
      (fun T => -(if E_bad (graphOfFinset T) then (1 : ℝ) else 0)) =
      -powersetExp (edgePairs n) p (fun T => if E_bad (graphOfFinset T) then 1 else 0) := by
    simp [powersetExp, mul_neg, Finset.sum_neg_distrib]
  have hneg2 : powersetExp (edgePairs n) p
      (fun T => W (graphOfFinset T) * -(if E_bad (graphOfFinset T) then (1 : ℝ) else 0)) =
      -powersetExp (edgePairs n) p
        (fun T => if E_bad (graphOfFinset T) then W (graphOfFinset T) else 0) := by
    simp only [powersetExp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hE : E_bad (graphOfFinset T) <;> simp [hE]
  rw [hneg1, hneg2] at hFKG
  linarith

/-- **Conditional Finite Graph-Level Harris / FKG Factoring (`Spec_conditional_harris_factoring`).**
Conditioned on any forced-absent pair set `B`, for any edge-increasing `W` and edge-decreasing
`E_bad`, `E[W * 1_{E_bad} | B absent] ≤ P(E_bad | B absent) * E[W | B absent]`. -/
theorem conditional_harris_factoring (n : ℕ) (p : ℝ) (B : Finset (Sym2 (Fin n)))
    (W : SimpleGraph (Fin n) → ℝ) (E_bad : SimpleGraph (Fin n) → Prop)
    (hp0 : 0 < p) (hp1 : p < 1)
    (_hW_nn : ∀ G, 0 ≤ W G)
    (hW_inc : isEdgeIncreasing W) (hE_dec : isEdgeDecreasingEvent E_bad) :
    condAbsentExp n p B (fun G => if E_bad G then W G else 0) ≤
      condAbsentProb n p B E_bad * condAbsentExp n p B W := by
  unfold condAbsentProb
  rw [condAbsentExp_eq_powersetExp hp1, condAbsentExp_eq_powersetExp hp1,
    condAbsentExp_eq_powersetExp hp1]
  set U := edgePairs n \ B
  have hUep : ∀ T ∈ U.powerset, T ⊆ edgePairs n := fun T hT =>
    (Finset.mem_powerset.mp hT).trans Finset.sdiff_subset
  have hf : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, T₁ ⊆ T₂ →
      W (graphOfFinset T₁) ≤ W (graphOfFinset T₂) := fun T₁ h₁ T₂ h₂ hle =>
    hW_inc _ _ (graphOfFinset_mono (hUep T₁ h₁) (hUep T₂ h₂) hle)
  have hg : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, T₁ ⊆ T₂ →
      (-(if E_bad (graphOfFinset T₁) then (1 : ℝ) else 0)) ≤
      (-(if E_bad (graphOfFinset T₂) then (1 : ℝ) else 0)) := by
    intro T₁ h₁ T₂ h₂ hle
    have hG := graphOfFinset_mono (hUep T₁ h₁) (hUep T₂ h₂) hle
    by_cases h2 : E_bad (graphOfFinset T₂)
    · have h1 := hE_dec _ _ hG h2
      simp [h1, h2]
    · by_cases h1 : E_bad (graphOfFinset T₁) <;> simp [h1, h2]
  have hFKG := powerset_fkg_increasing U (le_of_lt hp0) (le_of_lt hp1) hf hg
  have hneg1 : powersetExp U p
      (fun T => -(if E_bad (graphOfFinset T) then (1 : ℝ) else 0)) =
      -powersetExp U p (fun T => if E_bad (graphOfFinset T) then 1 else 0) := by
    simp [powersetExp, mul_neg, Finset.sum_neg_distrib]
  have hneg2 : powersetExp U p
      (fun T => W (graphOfFinset T) * -(if E_bad (graphOfFinset T) then (1 : ℝ) else 0)) =
      -powersetExp U p
        (fun T => if E_bad (graphOfFinset T) then W (graphOfFinset T) else 0) := by
    simp only [powersetExp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hE : E_bad (graphOfFinset T) <;> simp [hE]
  rw [hneg1, hneg2] at hFKG
  linarith

/-- **Finite Harris Denominator Recovery (finite core; assumes `hprob` and `hgood`).**
Given an assumed bad-event probability `hprob` and good-event comparison `hgood`, recovers
`E[W_D | B absent] ≤ (1 - ε)⁻¹ * M * E[W_full | B absent]` via `conditional_harris_factoring`.
Verifying that concrete Section 33 bad events are decreasing with `n^{-10}` probability remains
paper-only. -/
theorem harris_denominator_recovery (n : ℕ) (p ε M : ℝ) (B : Finset (Sym2 (Fin n)))
    (W_D W_full : SimpleGraph (Fin n) → ℝ) (E_bad : SimpleGraph (Fin n) → Prop)
    (hp0 : 0 < p) (hp1 : p < 1) (_hε0 : 0 ≤ ε) (hε1 : ε < 1) (hM : 0 ≤ M)
    (hWD_nn : ∀ G, 0 ≤ W_D G) (hWf_nn : ∀ G, 0 ≤ W_full G)
    (hWD_inc : isEdgeIncreasing W_D) (hE_dec : isEdgeDecreasingEvent E_bad)
    (hprob : condAbsentProb n p B E_bad ≤ ε)
    (hgood : ∀ G, avoidsPairs B G → ¬ E_bad G → W_D G ≤ M * W_full G) :
    condAbsentExp n p B W_D ≤ (1 - ε)⁻¹ * M * condAbsentExp n p B W_full := by
  have hsplit : condAbsentExp n p B W_D =
      condAbsentExp n p B (fun G => if E_bad G then W_D G else 0) +
      condAbsentExp n p B (fun G => if E_bad G then 0 else W_D G) := by
    rw [condAbsentExp_eq_powersetExp hp1, condAbsentExp_eq_powersetExp hp1,
      condAbsentExp_eq_powersetExp hp1]
    simp only [powersetExp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hE : E_bad (graphOfFinset T) <;> simp [hE]
  have hbad := conditional_harris_factoring n p B W_D E_bad hp0 hp1 hWD_nn hWD_inc hE_dec
  have hWD_exp_nn : 0 ≤ condAbsentExp n p B W_D := by
    rw [condAbsentExp_eq_powersetExp hp1]
    exact Finset.sum_nonneg fun T _ =>
      mul_nonneg (bernoulliWeight_nonneg _ (le_of_lt hp0) (le_of_lt hp1) T) (hWD_nn _)
  have hbad_eps : condAbsentExp n p B (fun G => if E_bad G then W_D G else 0) ≤
      ε * condAbsentExp n p B W_D :=
    le_trans hbad (mul_le_mul_of_nonneg_right hprob hWD_exp_nn)
  have hgood_exp : condAbsentExp n p B (fun G => if E_bad G then 0 else W_D G) ≤
      M * condAbsentExp n p B W_full := by
    rw [condAbsentExp_eq_powersetExp hp1, condAbsentExp_eq_powersetExp hp1]
    have hmul : M * powersetExp (edgePairs n \ B) p (fun E => W_full (graphOfFinset E)) =
        powersetExp (edgePairs n \ B) p (fun E => M * W_full (graphOfFinset E)) := by
      simp only [powersetExp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hmul]
    refine powersetExp_mono _ (le_of_lt hp0) (le_of_lt hp1) fun T hT => ?_
    have hTU : T ⊆ edgePairs n \ B := Finset.mem_powerset.mp hT
    have hTep : T ⊆ edgePairs n := hTU.trans Finset.sdiff_subset
    have hav : avoidsPairs B (graphOfFinset T) := by
      intro e heB heG
      rw [edgeFinset_graphOfFinset hTep] at heG
      exact (Finset.mem_sdiff.mp (hTU heG)).2 heB
    by_cases hE : E_bad (graphOfFinset T)
    · simp only [hE, ↓reduceIte]
      exact mul_nonneg hM (hWf_nn _)
    · simp only [hE, ↓reduceIte]
      exact hgood _ hav hE
  have h1eps : 0 < 1 - ε := by linarith
  have hmain : (1 - ε) * condAbsentExp n p B W_D ≤ M * condAbsentExp n p B W_full := by
    linarith
  calc condAbsentExp n p B W_D
      = (1 - ε)⁻¹ * ((1 - ε) * condAbsentExp n p B W_D) := by
        rw [inv_mul_cancel_left₀ (ne_of_gt h1eps)]
    _ ≤ (1 - ε)⁻¹ * (M * condAbsentExp n p B W_full) :=
        mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr (le_of_lt h1eps))
    _ = (1 - ε)⁻¹ * M * condAbsentExp n p B W_full := by ring

/-! ## 4. Antitone Tail Conditioning Inequality (`1 / p_+` Bound) -/

/-- **Discrete Antitone Interval Conditioning (`Spec_decreasing_interval_conditioning`).** -/
theorem decreasing_interval_conditioning (p p_plus g_lo g_mid : ℝ)
    (hp0 : 0 < p) (hpp : p < p_plus) (_hp1 : p_plus ≤ 1)
    (_hg0 : 0 ≤ g_mid) (hgle : g_mid ≤ g_lo) :
    g_mid ≤ (p * g_lo + (p_plus - p) * g_mid) / p_plus := by
  have hp_pos : 0 < p_plus := lt_trans hp0 hpp
  rw [le_div_iff₀ hp_pos]
  nlinarith

/-- **3-Line Continuous Antitone Tail Conditioning Inequality (`E[g(U) | U ∈ [p, p_+)] ≤ (1/p_+) E[g(U)]`).**
For any nonnegative integrable function `g : ℝ → ℝ` that is antitone on `[0, p_+]`,
its conditional average on `[p, p_+]` is at most `(1 / p_+)` times its integral on `[0, 1]`. -/
theorem antitone_interval_conditioning_le (p p_plus : ℝ) (g : ℝ → ℝ)
    (hp0 : 0 < p) (hpp : p < p_plus) (hp1 : p_plus ≤ 1)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x)
    (hanti : AntitoneOn g (Set.Icc 0 p_plus))
    (hint0p : IntervalIntegrable g MeasureTheory.volume 0 p)
    (hintpp : IntervalIntegrable g MeasureTheory.volume p p_plus)
    (hintp1 : IntervalIntegrable g MeasureTheory.volume p_plus 1) :
    (∫ x in p..p_plus, g x) / (p_plus - p) ≤ (1 / p_plus) * (∫ x in (0 : ℝ)..1, g x) := by
  have hpp_pos : 0 < p_plus - p := sub_pos.mpr hpp
  have hp_pos : 0 < p_plus := lt_trans hp0 hpp
  have hlo : p * g p ≤ ∫ x in (0 : ℝ)..p, g x := by
    have hconst : p * g p = ∫ _ in (0 : ℝ)..p, g p := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (le_of_lt hp0) intervalIntegrable_const hint0p ?_
    intro x hx
    exact hanti ⟨hx.1, le_trans hx.2 (le_of_lt hpp)⟩ ⟨le_of_lt hp0, le_of_lt hpp⟩ hx.2
  have hhi : ∫ x in p..p_plus, g x ≤ (p_plus - p) * g p := by
    have hconst : (p_plus - p) * g p = ∫ _ in p..p_plus, g p := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (le_of_lt hpp) hintpp intervalIntegrable_const ?_
    intro x hx
    exact hanti ⟨le_of_lt hp0, le_of_lt hpp⟩ ⟨le_trans (le_of_lt hp0) hx.1, hx.2⟩ hx.1
  have htail : 0 ≤ ∫ x in p_plus..1, g x :=
    intervalIntegral.integral_nonneg hp1 fun x hx =>
      hnn x ⟨le_trans (le_of_lt hp_pos) hx.1, hx.2⟩
  have hadd1 : (∫ x in (0 : ℝ)..p, g x) + (∫ x in p..p_plus, g x) =
      ∫ x in (0 : ℝ)..p_plus, g x :=
    intervalIntegral.integral_add_adjacent_intervals hint0p hintpp
  have hadd2 : (∫ x in (0 : ℝ)..p_plus, g x) + (∫ x in p_plus..1, g x) =
      ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_add_adjacent_intervals (hint0p.trans hintpp) hintp1
  have hcross : p_plus * (∫ x in p..p_plus, g x) ≤
      (p_plus - p) * (∫ x in (0 : ℝ)..1, g x) := by
    have h1 : p * (∫ x in p..p_plus, g x) ≤ p * ((p_plus - p) * g p) :=
      mul_le_mul_of_nonneg_left hhi (le_of_lt hp0)
    have h2 : (p_plus - p) * (p * g p) ≤ (p_plus - p) * (∫ x in (0 : ℝ)..p, g x) :=
      mul_le_mul_of_nonneg_left hlo (le_of_lt hpp_pos)
    have h3 : (p_plus - p) * (∫ x in (0 : ℝ)..p_plus, g x) ≤
        (p_plus - p) * (∫ x in (0 : ℝ)..1, g x) := by
      have : ∫ x in (0 : ℝ)..p_plus, g x ≤ ∫ x in (0 : ℝ)..1, g x := by linarith
      exact mul_le_mul_of_nonneg_left this (le_of_lt hpp_pos)
    nlinarith
  rw [div_le_iff₀ hpp_pos]
  calc ∫ x in p..p_plus, g x
      = (p_plus * (∫ x in p..p_plus, g x)) / p_plus := by
        rw [mul_div_cancel_left₀ _ (ne_of_gt hp_pos)]
    _ ≤ ((p_plus - p) * (∫ x in (0 : ℝ)..1, g x)) / p_plus :=
        div_le_div_of_nonneg_right hcross (le_of_lt hp_pos)
    _ = 1 / p_plus * (∫ x in (0 : ℝ)..1, g x) * (p_plus - p) := by ring

/-! ## 5. Interface 4: Two-Denominator Differentiation & Chromatic Moment Bridge -/

/-- **Two-Denominator `b₀ → (1 + η) b₀` Differentiation Bridge (`eq:v7-EY-second`).** -/
theorem two_denom_differentiation_bridge {ι : Type*} (s : Finset ι) (A Z_ω : ι → ℝ)
    (Z_aux g b η : ℝ)
    (hb : 0 < b) (hη : 0 < η) (hg : 0 ≤ g) (hZaux : 0 ≤ Z_aux)
    (hA : ∀ ω ∈ s, 0 ≤ A ω)
    (hZ : ∀ ω ∈ s, 0 ≤ Z_ω ω ∧ Z_ω ω ≤ Z_aux) :
    let Y := fun x => ∑ ω ∈ s, A ω / (Z_ω ω + g + x)
    let U := fun x => (Z_aux + g) / (Z_aux + g + x)
    Y b * U b ≥ Y b - (1 + η) * (Y b - Y ((1 + η) * b)) / η ∧
    U b - (1 + η) * (U b - U ((1 + η) * b)) / η ≥ (1 + η)⁻¹ * (U b) ^ 2 := by
  dsimp only
  set T := Z_aux + g
  have hT : 0 ≤ T := add_nonneg hZaux hg
  have hTb : 0 < T + b := by linarith
  have hTηb : 0 < T + (1 + η) * b := by nlinarith
  have h1η : 0 < 1 + η := by linarith
  constructor
  · have hdiff : (1 + η) * ((∑ ω ∈ s, A ω / (Z_ω ω + g + b)) -
        (∑ ω ∈ s, A ω / (Z_ω ω + g + (1 + η) * b))) / η =
        ∑ ω ∈ s, (A ω / (Z_ω ω + g + b)) *
          ((1 + η) * b / (Z_ω ω + g + (1 + η) * b)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have h1 : 0 < Z_ω ω + g + b := by linarith [(hZ ω hω).1]
      have h2 : 0 < Z_ω ω + g + (1 + η) * b := by nlinarith [(hZ ω hω).1]
      field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt hη]
      ring
    have h1mU : 1 - T / (T + b) = b / (T + b) := by
      field_simp [ne_of_gt hTb]; ring
    have hsum : (∑ ω ∈ s, A ω / (Z_ω ω + g + b)) * (b / (T + b)) ≤
        ∑ ω ∈ s, (A ω / (Z_ω ω + g + b)) *
          ((1 + η) * b / (Z_ω ω + g + (1 + η) * b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ω hω => ?_
      have h1 : 0 < Z_ω ω + g + b := by linarith [(hZ ω hω).1]
      have h2 : 0 < Z_ω ω + g + (1 + η) * b := by nlinarith [(hZ ω hω).1]
      have hfac : 0 ≤ A ω / (Z_ω ω + g + b) := div_nonneg (hA ω hω) (le_of_lt h1)
      refine mul_le_mul_of_nonneg_left ?_ hfac
      rw [div_le_div_iff₀ hTb h2]
      have hTz : 0 ≤ T - (Z_ω ω + g) := by dsimp [T]; linarith [(hZ ω hω).2]
      have hgap : (1 + η) * b * (T + b) - b * (Z_ω ω + g + (1 + η) * b) =
          b * (T - (Z_ω ω + g)) + η * b * T := by ring
      have hnn : 0 ≤ b * (T - (Z_ω ω + g)) + η * b * T := by positivity
      linarith
    have hcomb : (∑ ω ∈ s, A ω / (Z_ω ω + g + b)) * (1 - T / (T + b)) ≤
        (1 + η) * ((∑ ω ∈ s, A ω / (Z_ω ω + g + b)) -
          (∑ ω ∈ s, A ω / (Z_ω ω + g + (1 + η) * b))) / η := by
      rw [h1mU, hdiff]
      exact hsum
    linarith
  · have hlhs : T / (T + b) - (1 + η) * (T / (T + b) - T / (T + (1 + η) * b)) / η =
        T ^ 2 / ((T + b) * (T + (1 + η) * b)) := by
      field_simp [ne_of_gt hTb, ne_of_gt hTηb, ne_of_gt hη]
      ring
    have hrhs : (1 + η)⁻¹ * (T / (T + b)) ^ 2 =
        T ^ 2 / ((T + b) * ((1 + η) * (T + b))) := by
      field_simp [ne_of_gt hTb, ne_of_gt h1η]
    rw [ge_iff_le, hlhs, hrhs]
    refine div_le_div_of_nonneg_left (sq_nonneg T) (mul_pos hTb hTηb) ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hTb)

/-- **Normalized Second-Moment Markov Bridge to Mathlib's `G.chromaticNumber` (finite core).**
Assumes the coloring implication `hY_chi`, the L² approximation `hL2`, and the tail bound `hU`;
does not establish the manuscript's concrete first/second moments for the two-denominator count. -/
theorem normalized_moment_to_chromatic_upper (n k : ℕ) (p δ₁ δ₂ δ₃ : ℝ)
    (Y U_rat : SimpleGraph (Fin n) → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (_hδ₁ : 0 ≤ δ₁) (_hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1) (_hδ₃ : 0 ≤ δ₃)
    (hY_chi : ∀ G, 0 < Y G → G.chromaticNumber ≤ (k : ℕ∞))
    (hL2 : gnpExp n p (fun G => (Y G - U_rat G) ^ 2) ≤ δ₁)
    (hU : gnpProb n p (fun G => U_rat G < 1 - δ₂) ≤ δ₃) :
    gnpProb n p (fun G => (k : ℕ∞) < G.chromaticNumber) ≤ δ₃ + δ₁ / (1 - δ₂) ^ 2 := by
  have h1d : 0 < 1 - δ₂ := by linarith
  have h1d2 : 0 < (1 - δ₂) ^ 2 := sq_pos_of_pos h1d
  have hpt : ∀ G : SimpleGraph (Fin n),
      gnpWeight n p G * (if (k : ℕ∞) < G.chromaticNumber then (1 : ℝ) else 0) ≤
      gnpWeight n p G * (if U_rat G < 1 - δ₂ then (1 : ℝ) else 0) +
      (gnpWeight n p G * (Y G - U_rat G) ^ 2) / (1 - δ₂) ^ 2 := by
    intro G
    have hw : 0 ≤ gnpWeight n p G := gnpWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) G
    by_cases hchi : (k : ℕ∞) < G.chromaticNumber
    · have hYle : Y G ≤ 0 := by
        by_contra hgt
        push Not at hgt
        exact not_le_of_gt hchi (hY_chi G hgt)
      by_cases hUlt : U_rat G < 1 - δ₂
      · simp only [hchi, hUlt, ↓reduceIte]
        have hsq : 0 ≤ (gnpWeight n p G * (Y G - U_rat G) ^ 2) / (1 - δ₂) ^ 2 := by positivity
        linarith
      · push Not at hUlt
        simp only [hchi, not_lt.mpr hUlt, ↓reduceIte, mul_one, mul_zero, zero_add]
        have hgap : (1 - δ₂) ^ 2 ≤ (Y G - U_rat G) ^ 2 := by nlinarith
        have hmul : gnpWeight n p G * (1 - δ₂) ^ 2 ≤ gnpWeight n p G * (Y G - U_rat G) ^ 2 :=
          mul_le_mul_of_nonneg_left hgap hw
        exact (le_div_iff₀ h1d2).mpr hmul
    · simp only [hchi, ↓reduceIte, mul_zero]
      have h1 : 0 ≤ gnpWeight n p G * (if U_rat G < 1 - δ₂ then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (gnpWeight n p G * (Y G - U_rat G) ^ 2) / (1 - δ₂) ^ 2 := by positivity
      linarith
  have hsum : gnpProb n p (fun G => (k : ℕ∞) < G.chromaticNumber) ≤
      gnpProb n p (fun G => U_rat G < 1 - δ₂) +
      gnpExp n p (fun G => (Y G - U_rat G) ^ 2) / (1 - δ₂) ^ 2 := by
    rw [gnpProb_eq_exp_ind, gnpProb_eq_exp_ind, gnpExp, gnpExp, gnpExp, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun G _ => ?_
    convert hpt G using 2
    by_cases h : (k : ℕ∞) < G.chromaticNumber <;> simp [h]
  exact le_trans hsum (add_le_add hU (div_le_div_of_nonneg_right hL2 (le_of_lt h1d2)))

/-! ## 6. Finite Planting Cardinality Inclusion & `G(n, p) → G(n, m)` Slice Transfer -/

/-- **Finite Set-Intersection Cardinality Inclusion (`B² ≤ B |ℋ| ≤ N_{> f_rk}`).**
Pure subset inclusion and cardinality (`|ℬ| ≤ |ℋ|` and `ℬ × ℋ ⊆ {(M, M') : |M ∩ M'| > f_rk}`);
uses no Cauchy–Schwarz inequality and defines no random planting law.

**Non-vacuity note:** If `∅ ∈ ℋ` and `f_rk ≥ 0`, then `ℬ = ∅` (`B = 0`) vacuously because
`(M ∩ ∅).card = 0 ≤ f_rk`. Applications must instantiate `ℋ` as a fixed-rank family (with
block/matching rank `> f_rk`) and supply the external planted probability bound on `N_{> f_rk}`. -/
theorem finite_planting_cardinality_inclusion {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (f_rk : ℕ) :
    let B := (ℋ.filter (fun M => ∀ M' ∈ ℋ, f_rk < (M ∩ M').card)).card
    let N_gt := ((ℋ ×ˢ ℋ).filter (fun p => f_rk < (p.1 ∩ p.2).card)).card
    B ^ 2 ≤ B * ℋ.card ∧ B * ℋ.card ≤ N_gt := by
  dsimp only
  set ℬ := ℋ.filter (fun M => ∀ M' ∈ ℋ, f_rk < (M ∩ M').card)
  constructor
  · rw [sq]
    exact Nat.mul_le_mul_left ℬ.card (Finset.card_filter_le _ _)
  · rw [← Finset.card_product]
    refine Finset.card_le_card fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨h1H, hall⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1H, h2⟩, hall p.2 h2⟩

/-- **Graph-Level Matching Specialization of `finite_planting_cardinality_inclusion`.**
In applications, `cand` must be restricted to a fixed-rank family of candidate matchings
(excluding `∅` and matchings of size `≤ f_rk`) so `B` is non-vacuous. -/
theorem finite_planting_cardinality_inclusion_matchings {n : ℕ} (G : SimpleGraph (Fin n))
    (cand : Finset (Finset (Finset (Fin n)))) (f_rk : ℕ) :
    let B := ((availableMatchings G cand).filter
      (fun M => ∀ M' ∈ availableMatchings G cand, f_rk < (M ∩ M').card)).card
    let N_gt := (((availableMatchings G cand) ×ˢ (availableMatchings G cand)).filter
      (fun p => f_rk < (p.1 ∩ p.2).card)).card
    B ^ 2 ≤ B * (availableMatchings G cand).card ∧
      B * (availableMatchings G cand).card ≤ N_gt := by
  dsimp only
  convert finite_planting_cardinality_inclusion (availableMatchings G cand) f_rk

/-- Cardinality of `graphsWithEdges n m` equals `C(C(n, 2), m)`. -/
theorem card_graphsWithEdges (n m : ℕ) :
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

/-- Exact Binomial edge-count slice probability in `G(n, p)`. -/
theorem gnpProb_slice_eq (n m : ℕ) (p : ℝ) :
    gnpProb n p (fun G => G.edgeFinset.card = m) =
      ((n.choose 2).choose m : ℝ) * p ^ m * (1 - p) ^ (n.choose 2 - m) := by
  unfold gnpProb
  have h2 : ∑ G ∈ graphsWithEdges n m, gnpWeight n p G =
      ∑ _G ∈ graphsWithEdges n m, p ^ m * (1 - p) ^ (n.choose 2 - m) := by
    refine Finset.sum_congr rfl fun G hG => ?_
    have hm : G.edgeFinset.card = m := (Finset.mem_filter.mp hG).2
    unfold gnpWeight
    rw [hm]
  have h3 : ∑ _G ∈ graphsWithEdges n m, p ^ m * (1 - p) ^ (n.choose 2 - m) =
      ((n.choose 2).choose m : ℝ) * p ^ m * (1 - p) ^ (n.choose 2 - m) := by
    rw [Finset.sum_const, card_graphsWithEdges, nsmul_eq_mul, mul_assoc]
  trans (∑ G ∈ graphsWithEdges n m, gnpWeight n p G)
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext G; simp [graphsWithEdges]
  · exact h2.trans h3

theorem gnpProb_slice_pos {n m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ n.choose 2) :
    0 < gnpProb n p (fun G => G.edgeFinset.card = m) := by
  rw [gnpProb_slice_eq]
  have hch : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm
  have h1p : 0 < 1 - p := by linarith
  positivity

/-- **Exact `G(n, p) → G(n, m)` Slice Transfer Inequality (Multiplicative Form).** -/
theorem gnp_to_gnm_slice_transfer (n m : ℕ) (p : ℝ) (F : SimpleGraph (Fin n) → Prop)
    (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ n.choose 2) :
    gnmProb n m F * gnpProb n p (fun G => G.edgeFinset.card = m) ≤ gnpProb n p F := by
  rw [gnmProb, gnpProb_slice_eq]
  have hch : ((n.choose 2).choose m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hm)
  have hlhs : ((((graphsWithEdges n m).filter F).card : ℝ) / ((n.choose 2).choose m : ℝ)) *
      (((n.choose 2).choose m : ℝ) * p ^ m * (1 - p) ^ (n.choose 2 - m)) =
      ∑ G ∈ (graphsWithEdges n m).filter F, gnpWeight n p G := by
    have hsum : ∑ G ∈ (graphsWithEdges n m).filter F, gnpWeight n p G =
        (((graphsWithEdges n m).filter F).card : ℝ) * (p ^ m * (1 - p) ^ (n.choose 2 - m)) := by
      have hconst : ∑ G ∈ (graphsWithEdges n m).filter F, gnpWeight n p G =
          ∑ _G ∈ (graphsWithEdges n m).filter F, (p ^ m * (1 - p) ^ (n.choose 2 - m)) := by
        refine Finset.sum_congr rfl fun G hG => ?_
        have hGm : G.edgeFinset.card = m :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
        unfold gnpWeight
        rw [hGm]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    field_simp [hch]
  rw [hlhs]
  unfold gnpProb
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro G hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2⟩
  · intro G _ _
    exact gnpWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) G

/-- **Exact `G(n, p) → G(n, m)` Slice Transfer Inequality (Division Form).**
`P_{G_m}(F) ≤ P_{G_p}(F) / P(e(G) = m)`. -/
theorem gnp_to_gnm_slice_transfer_div (n m : ℕ) (p : ℝ) (F : SimpleGraph (Fin n) → Prop)
    (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ n.choose 2) :
    gnmProb n m F ≤ gnpProb n p F / gnpProb n p (fun G => G.edgeFinset.card = m) :=
  (le_div_iff₀ (gnpProb_slice_pos hp0 hp1 hm)).mpr (gnp_to_gnm_slice_transfer n m p F hp0 hp1 hm)

/-- **Finite Law of Total Probability over Pairwise-Disjoint Winner Events in `G(n, p)`.**
Given a finite family of pairwise-disjoint winner events `{W_i}_{i ∈ winners}` covering `E_ad`,
if every winner `i ∈ winners` satisfies the conditional failure bound
`P(W_i ∧ F) ≤ δ * P(W_i)` (division-free form of `P(F | W_i) ≤ δ`), then
`P(E_ad ∧ F) ≤ δ`. -/
theorem gnpProb_disjoint_winners_conditioning {ι : Type*} [DecidableEq ι]
    (n : ℕ) (p δ : ℝ) (winners : Finset ι)
    (W : ι → SimpleGraph (Fin n) → Prop)
    (E_ad F : SimpleGraph (Fin n) → Prop)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ)
    (hdisj : ∀ i ∈ winners, ∀ j ∈ winners, i ≠ j → ∀ G, ¬ (W i G ∧ W j G))
    (hcov : ∀ G, E_ad G → ∃ i ∈ winners, W i G)
    (hcond_w : ∀ i ∈ winners,
      gnpProb n p (fun G => W i G ∧ F G) ≤ δ * gnpProb n p (W i)) :
    gnpProb n p (fun G => E_ad G ∧ F G) ≤ δ := by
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
        · intro hnot
          exact absurd hi₀ hnot
      linarith
    · have hnot : ∀ i ∈ winners, ¬ W i G := fun i hi hWi => hex ⟨i, hi, hWi⟩
      have hsum_zero : ∑ i ∈ winners, (if W i G then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hnot i hi]
      linarith
  have hstep1 : gnpProb n p (fun G => E_ad G ∧ F G) ≤
      ∑ i ∈ winners, gnpProb n p (fun G => W i G ∧ F G) := by
    rw [gnpProb_eq_exp_ind]
    simp_rw [gnpProb_eq_exp_ind, gnpExp]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun G _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (gnpWeight_nonneg hp0 hp1 G)
    by_cases hEF : E_ad G ∧ F G
    · rcases hcov G hEF.1 with ⟨i₀, hi₀, hWi₀⟩
      have hsingle := Finset.single_le_sum
        (f := fun i => @ite ℝ (W i G ∧ F G) (Classical.propDecidable _) 1 0)
        (fun i _ => by split_ifs <;> norm_num) hi₀
      simpa [hEF, hWi₀, hEF.2] using hsingle
    · simp only [hEF, ↓reduceIte]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hstep2 : ∑ i ∈ winners, gnpProb n p (fun G => W i G ∧ F G) ≤
      δ * ∑ i ∈ winners, gnpProb n p (W i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hcond_w i hi
  have hstep3 : ∑ i ∈ winners, gnpProb n p (W i) ≤ 1 := by
    calc ∑ i ∈ winners, gnpProb n p (W i)
        = ∑ G : SimpleGraph (Fin n),
            gnpWeight n p G * ∑ i ∈ winners, (if W i G then (1 : ℝ) else 0) := by
          simp_rw [gnpProb_eq_exp_ind, gnpExp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun G _ => by rw [← Finset.mul_sum]
      _ ≤ ∑ G : SimpleGraph (Fin n), gnpWeight n p G * (1 : ℝ) := by
          refine Finset.sum_le_sum fun G _ =>
            mul_le_mul_of_nonneg_left (hpt_disj G) (gnpWeight_nonneg hp0 hp1 G)
      _ = gnpProb n p (fun _ => True) := by
          rw [gnpProb_eq_exp_ind, gnpExp]
          simp
      _ = 1 := gnpProb_univ n p
  calc gnpProb n p (fun G => E_ad G ∧ F G)
      ≤ ∑ i ∈ winners, gnpProb n p (fun G => W i G ∧ F G) := hstep1
    _ ≤ δ * ∑ i ∈ winners, gnpProb n p (W i) := hstep2
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hstep3 hδ
    _ = δ := mul_one δ

/-- **Graph-Level Winner-Conditioned Chromatic Slice Bridge (`G(n, p) → G(n, m)`).**
Performs the explicit law-of-total-probability conditioning over a finite family of
pairwise-disjoint winner events `{W_i}_{i ∈ winners}` covering `E_ad`, each with conditional
failure bound `P(W_i ∧ χ(G) > k_target(G)) ≤ δ * P(W_i)`, and transfers the resulting bound
from `G(n, p)` to `G(n, m)`. Bounding `gnmProb (¬ E_ad)` and proving `hcond_w` for concrete
winners remain external inputs. -/
theorem winner_conditioned_slice_chromatic_bridge {ι : Type*} [DecidableEq ι]
    (n m : ℕ) (p δ : ℝ) (winners : Finset ι)
    (W : ι → SimpleGraph (Fin n) → Prop)
    (E_ad : SimpleGraph (Fin n) → Prop) (k_target : SimpleGraph (Fin n) → ℕ)
    (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ n.choose 2) (hδ : 0 ≤ δ)
    (hdisj : ∀ i ∈ winners, ∀ j ∈ winners, i ≠ j → ∀ G, ¬ (W i G ∧ W j G))
    (hcov : ∀ G, E_ad G → ∃ i ∈ winners, W i G)
    (hcond_w : ∀ i ∈ winners,
      gnpProb n p (fun G => W i G ∧ (k_target G : ℕ∞) < G.chromaticNumber) ≤
        δ * gnpProb n p (W i)) :
    gnmProb n m (fun G => (k_target G : ℕ∞) < G.chromaticNumber) ≤
      gnmProb n m (fun G => ¬ E_ad G) +
      δ / gnpProb n p (fun G => G.edgeFinset.card = m) := by
  have hcond : gnpProb n p (fun G => E_ad G ∧ (k_target G : ℕ∞) < G.chromaticNumber) ≤ δ :=
    gnpProb_disjoint_winners_conditioning n p δ winners W E_ad
      (fun G => (k_target G : ℕ∞) < G.chromaticNumber)
      (le_of_lt hp0) (le_of_lt hp1) hδ hdisj hcov hcond_w
  have hsub : ((graphsWithEdges n m).filter (fun G => (k_target G : ℕ∞) < G.chromaticNumber)).card ≤
      ((graphsWithEdges n m).filter (fun G => ¬ E_ad G)).card +
      ((graphsWithEdges n m).filter (fun G => E_ad G ∧ (k_target G : ℕ∞) < G.chromaticNumber)).card := by
    calc ((graphsWithEdges n m).filter (fun G => (k_target G : ℕ∞) < G.chromaticNumber)).card
        ≤ (((graphsWithEdges n m).filter (fun G => ¬ E_ad G)) ∪
            ((graphsWithEdges n m).filter
              (fun G => E_ad G ∧ (k_target G : ℕ∞) < G.chromaticNumber))).card := by
          refine Finset.card_le_card fun G hG => ?_
          rcases Finset.mem_filter.mp hG with ⟨hGm, hchi⟩
          by_cases had : E_ad G
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hGm, had, hchi⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hGm, had⟩)
      _ ≤ _ := Finset.card_union_le _ _
  have hch_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm
  have hunion : gnmProb n m (fun G => (k_target G : ℕ∞) < G.chromaticNumber) ≤
      gnmProb n m (fun G => ¬ E_ad G) +
      gnmProb n m (fun G => E_ad G ∧ (k_target G : ℕ∞) < G.chromaticNumber) := by
    unfold gnmProb
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hch_pos)
    have hcast : (((graphsWithEdges n m).filter
        (fun G => (k_target G : ℕ∞) < G.chromaticNumber)).card : ℝ) ≤
        (((graphsWithEdges n m).filter (fun G => ¬ E_ad G)).card : ℝ) +
        (((graphsWithEdges n m).filter
          (fun G => E_ad G ∧ (k_target G : ℕ∞) < G.chromaticNumber)).card : ℝ) := by
      exact_mod_cast hsub
    convert hcast using 1
    · congr 1; apply congrArg Finset.card; ext G; simp
    · congr 1
      · congr 1; apply congrArg Finset.card; ext G; simp
      · congr 1; apply congrArg Finset.card; ext G; simp
  have hslice := gnp_to_gnm_slice_transfer_div n m p
    (fun G => E_ad G ∧ (k_target G : ℕ∞) < G.chromaticNumber) hp0 hp1 hm
  have hdiv : gnpProb n p (fun G => E_ad G ∧ (k_target G : ℕ∞) < G.chromaticNumber) /
        gnpProb n p (fun G => G.edgeFinset.card = m) ≤
      δ / gnpProb n p (fun G => G.edgeFinset.card = m) :=
    div_le_div_of_nonneg_right hcond (le_of_lt (gnpProb_slice_pos hp0 hp1 hm))
  linarith

end ChiGnp.Section33Fortress
