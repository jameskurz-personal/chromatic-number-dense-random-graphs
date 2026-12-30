module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-!
# Module 3: Finite Boundary, Stein, and Theorem C0 Core (`BoundaryAndSteinCore`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Kernel-verified finite probability, algebraic, combinatorial, and graph-level core theorems
supporting Paper II (`chromatic-number-dense-random-graphs`), specifically:

1. **Theorem C0 Finite Core (`thm:C0-graph-lift`, Section 9 / `subsec:C0-graph-lift`):**
   - Exact finite probability space (`FinProbSpace`), Cauchy–Schwarz, `L^1 ≤ L^2`, and `L^2`
     triangle inequality (`finProb_cauchy_schwarz`, `finProb_L1_le_L2`, `finProb_L2_triangle`).
   - Exact finite Law of Total Expectation (`law_of_total_expectation`) and Law of Total Variance
     (`law_of_total_variance`) over an arbitrary finite partition `π : Ω → ι`.
   - Exact finite `L^2` projection-residual / `1`-Wasserstein Lipschitz transfer
     (`L2_lipschitz_expectation_bound`), standard-deviation sandwich (`variance_sqrt_sandwich`),
     and raw variance transfer bound (`raw_variance_transfer_bound`).

2. **Section 10.7 Finite Algebraic & Combinatorial Core (`lem:L7-loop-switch`, `lem:L7-irreg-2nd`,
   `prop:L7-vertical-branch`):**
   - Full general Maclaurin inequality for elementary symmetric means (`elemSymm_mean_le_pow_mean`),
     proved by finite two-variable smoothing induction.
   - Exact parallel-copy configuration-model degree-factor decomposition (`cm_degFactor_eq_elemSymm`),
     multiplicative Maclaurin domination `T̂_j(D) T̂_m^reg ≤ T̂_j^reg T̂_m(D)` (`cm_T_hat_maclaurin_le`),
     and near-diagonal regular falling-factorial ratio (`cm_near_diagonal_regular_ratio`).
   - Exact fourth-order inverse-degree moment expansion (`cm_inv_degree_fourth_order_expansion`)
     and exact quadratic/cubic cancellation at `jh = N / d` (`cm_cubic_cancellation_at_Nd`),
     paired with the exact empirical variance shift under matching deletion
     (`loop_switch_empirical_variance_shift`).
   - Exact linear-and-quadratic typical-degree expansion cancellation around `D_0`
     (`typical_degree_linear_quad_cancellation`) and analytic `Real.log` sandwich for
     `ln((Nd)^N / (Nd)_N)` with `-N / (2 D_0)` and critical-shift `S_N^crit` cancellation
     (`falling_factorial_log_ratio_sandwich`).

3. **Section 10.8 `(GB+)` Finite Stein & Saturation Core (`lem:gbplus-exp-stein`,
   `thm:gbplus-front`, `cor:gbplus-unfolding`):**
   - Exact finite two-count covariance local-neighborhood decomposition
     (`two_count_covariance_local_decomp`).
   - Exact Poisson–Binomial / Bernoulli-increment Stein discrepancy identity on the product space
     `Fin N → Bool` (`bernoulli_product_stein_discrepancy`).
   - Exact bivariate Poisson Stein local-dependency identity
     (`bivariate_stein_local_neighborhood_identity`) and bivariate Chen–Stein second-difference
     bound (`bivariate_stein_second_diff_bound`).
   - Exact linearised bivariate max-root formula and nonnegative-margin pinning
     (`gbplus_linearized_max_root_identity`).
   - Deterministic `SimpleGraph (Fin n)` packing ceiling lower bound
     (`chromatic_top_packing_ceiling_lower`) and exact `(GB+)` ceiling-integer saturation pin over
     Mathlib's `G.chromaticNumber` (`gbplus_saturation_ceiling_pin`).
   - Exact Gaussian unfolding mean/variance/covariance/determinant identities
     (`unfolding_score_variance_covariance`) and sign/parameterization consistency across fixed
     density `A ∈ (1/3, 1/2)` and the balanced hinge (`unfolding_hinge_and_fixed_density_consistency`).

**Explicit Paper-Only Scope Boundary:** All asymptotic `n → ∞` limits, Stirling/Laplace estimates,
random-graph couplings (`G_p ↔ G_m`), hypergraph loop-switching McDiarmid tails, Spread Lemma
completions, and weak convergence (`→^d`) statements remain paper-only and are NOT formalized here.
-/

@[expose] public section

namespace Paper2.BoundaryAndSteinCore

open Finset
open scoped BigOperators Classical

/-! ===========================================================================
    SECTION 1: Theorem C0 Finite Probability, Total Variance & L² Lift Core
    (Paper II, Section `subsec:C0-graph-lift`, Theorem `thm:C0-graph-lift`)
    =========================================================================== -/

/-- A finite probability space on a `Fintype Ω` with nonnegative weights summing to `1`. -/
structure FinProbSpace (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω : Ω, w ω = 1

namespace FinProbSpace

variable {Ω : Type*} [Fintype Ω]

/-- Finite expectation `𝔼[X] = ∑_ω w(ω) X(ω)`. -/
def E (μ : FinProbSpace Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.w ω * X ω

/-- Finite covariance `Cov(X, Y) = 𝔼[(X - 𝔼[X])(Y - 𝔼[Y])]`. -/
def Cov (μ : FinProbSpace Ω) (X Y : Ω → ℝ) : ℝ :=
  μ.E (fun ω => (X ω - μ.E X) * (Y ω - μ.E Y))

/-- Finite variance `Var(X) = 𝔼[(X - 𝔼[X])²]`. -/
def Var (μ : FinProbSpace Ω) (X : Ω → ℝ) : ℝ :=
  μ.E (fun ω => (X ω - μ.E X) ^ 2)

/-- Finite `L²` norm `‖X‖_{L²} = √(𝔼[X²])`. -/
noncomputable def L2Norm (μ : FinProbSpace Ω) (X : Ω → ℝ) : ℝ :=
  Real.sqrt (μ.E (fun ω => X ω ^ 2))

/-- Probability mass of the fiber `{ω | π ω = i}` of a finite partition map `π : Ω → ι`. -/
noncomputable def fiberProb {ι : Type*} (μ : FinProbSpace Ω) (π : Ω → ι) (i : ι) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω

/-- Conditional expectation `𝔼[X | π = i]` (set to `0` on zero-mass fibers). -/
noncomputable def condExp {ι : Type*} (μ : FinProbSpace Ω) (π : Ω → ι) (X : Ω → ℝ) (i : ι) : ℝ :=
  if μ.fiberProb π i = 0 then 0
  else (∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * X ω) / μ.fiberProb π i

/-- Conditional variance `Var(X | π = i)` (set to `0` on zero-mass fibers). -/
noncomputable def condVar {ι : Type*} (μ : FinProbSpace Ω) (π : Ω → ι) (X : Ω → ℝ) (i : ι) : ℝ :=
  if μ.fiberProb π i = 0 then 0
  else (∑ ω ∈ Finset.univ.filter (fun ω => π ω = i),
          μ.w ω * (X ω - μ.condExp π X i) ^ 2) / μ.fiberProb π i

private lemma E_const (μ : FinProbSpace Ω) (c : ℝ) : μ.E (fun _ => c) = c := by
  simp only [E, ← Finset.sum_mul, μ.sum_w, one_mul]

private lemma E_add (μ : FinProbSpace Ω) (X Y : Ω → ℝ) :
    μ.E (fun ω => X ω + Y ω) = μ.E X + μ.E Y := by
  simp only [E, mul_add, Finset.sum_add_distrib]

private lemma E_sub (μ : FinProbSpace Ω) (X Y : Ω → ℝ) :
    μ.E (fun ω => X ω - Y ω) = μ.E X - μ.E Y := by
  simp only [E, mul_sub, Finset.sum_sub_distrib]

private lemma E_const_mul (μ : FinProbSpace Ω) (c : ℝ) (X : Ω → ℝ) :
    μ.E (fun ω => c * X ω) = c * μ.E X := by
  simp only [E, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

private lemma E_nonneg (μ : FinProbSpace Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ μ.E X :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (μ.w_nonneg ω) (hX ω))

private lemma E_mono (μ : FinProbSpace Ω) {X Y : Ω → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) :
    μ.E X ≤ μ.E Y :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hXY ω) (μ.w_nonneg ω))

private lemma Var_nonneg (μ : FinProbSpace Ω) (X : Ω → ℝ) : 0 ≤ μ.Var X :=
  μ.E_nonneg (fun _ => sq_nonneg _)

private lemma Var_eq_E_sq_sub_sq_E (μ : FinProbSpace Ω) (X : Ω → ℝ) :
    μ.Var X = μ.E (fun ω => X ω ^ 2) - (μ.E X) ^ 2 := by
  have h : (fun ω => (X ω - μ.E X) ^ 2) =
      (fun ω => X ω ^ 2 - 2 * μ.E X * X ω + (μ.E X) ^ 2) := by
    ext ω; ring
  rw [Var, h, μ.E_add, μ.E_sub, μ.E_const_mul, μ.E_const]
  ring

private lemma Cov_eq_E_mul_sub (μ : FinProbSpace Ω) (X Y : Ω → ℝ) :
    μ.Cov X Y = μ.E (fun ω => X ω * Y ω) - μ.E X * μ.E Y := by
  have h : (fun ω => (X ω - μ.E X) * (Y ω - μ.E Y)) =
      (fun ω => X ω * Y ω - μ.E Y * X ω - μ.E X * Y ω + μ.E X * μ.E Y) := by
    ext ω; ring
  rw [Cov, h, μ.E_add, μ.E_sub, μ.E_sub, μ.E_const_mul, μ.E_const_mul, μ.E_const]
  ring

private lemma fiberProb_eq_zero_imp {ι : Type*} (μ : FinProbSpace Ω) (π : Ω → ι) {i : ι}
    (h0 : μ.fiberProb π i = 0) {ω : Ω} (hω : π ω = i) : μ.w ω = 0 := by
  have hmem : ω ∈ Finset.univ.filter (fun ω' => π ω' = i) := by simp [hω]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => μ.w_nonneg u)).mp h0 ω hmem

private lemma fiberProb_mul_condExp {ι : Type*} (μ : FinProbSpace Ω) (π : Ω → ι)
    (X : Ω → ℝ) (i : ι) :
    μ.fiberProb π i * μ.condExp π X i =
      ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * X ω := by
  unfold condExp
  split_ifs with h0
  · rw [h0, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun ω hω => ?_)
    have hπ : π ω = i := (Finset.mem_filter.mp hω).2
    rw [μ.fiberProb_eq_zero_imp π h0 hπ, zero_mul]
  · exact mul_div_cancel₀ _ h0

private lemma fiberProb_mul_condVar {ι : Type*} (μ : FinProbSpace Ω) (π : Ω → ι)
    (X : Ω → ℝ) (i : ι) :
    μ.fiberProb π i * μ.condVar π X i =
      ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * (X ω - μ.condExp π X i) ^ 2 := by
  unfold condVar
  split_ifs with h0
  · rw [h0, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun ω hω => ?_)
    have hπ : π ω = i := (Finset.mem_filter.mp hω).2
    rw [μ.fiberProb_eq_zero_imp π h0 hπ, zero_mul]
  · exact mul_div_cancel₀ _ h0

end FinProbSpace

/-- **Theorem 1 (`finProb_cauchy_schwarz`).**
Exact finite-space Cauchy–Schwarz inequality `(𝔼[XY])² ≤ 𝔼[X²] 𝔼[Y²]`. -/
theorem finProb_cauchy_schwarz {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (X Y : Ω → ℝ) :
    (μ.E (fun ω => X ω * Y ω)) ^ 2 ≤
      μ.E (fun ω => X ω ^ 2) * μ.E (fun ω => Y ω ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ω))
    (f := fun ω => Real.sqrt (μ.w ω) * X ω) (g := fun ω => Real.sqrt (μ.w ω) * Y ω)
  have hlhs : ∑ ω : Ω, (Real.sqrt (μ.w ω) * X ω) * (Real.sqrt (μ.w ω) * Y ω) =
      μ.E (fun ω => X ω * Y ω) := by
    unfold FinProbSpace.E
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    calc (Real.sqrt (μ.w ω) * X ω) * (Real.sqrt (μ.w ω) * Y ω)
        = (Real.sqrt (μ.w ω) * Real.sqrt (μ.w ω)) * (X ω * Y ω) := by ring
      _ = μ.w ω * (X ω * Y ω) := by rw [Real.mul_self_sqrt (μ.w_nonneg ω)]
  have hr1 : ∑ ω : Ω, (Real.sqrt (μ.w ω) * X ω) ^ 2 = μ.E (fun ω => X ω ^ 2) := by
    unfold FinProbSpace.E
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [mul_pow, Real.sq_sqrt (μ.w_nonneg ω)]
  have hr2 : ∑ ω : Ω, (Real.sqrt (μ.w ω) * Y ω) ^ 2 = μ.E (fun ω => Y ω ^ 2) := by
    unfold FinProbSpace.E
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [mul_pow, Real.sq_sqrt (μ.w_nonneg ω)]
  rw [hlhs, hr1, hr2] at hcs
  exact hcs

/-- **Theorem 2 (`finProb_L1_le_L2`).**
Exact finite-space `L¹ ≤ L²` bound `|𝔼[X]| ≤ 𝔼[|X|] ≤ ‖X‖_{L²}`. -/
theorem finProb_L1_le_L2 {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (X : Ω → ℝ) :
    |μ.E X| ≤ μ.E (fun ω => |X ω|) ∧ μ.E (fun ω => |X ω|) ≤ μ.L2Norm X := by
  constructor
  · unfold FinProbSpace.E
    calc |∑ ω : Ω, μ.w ω * X ω|
        ≤ ∑ ω : Ω, |μ.w ω * X ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : Ω, μ.w ω * |X ω| := by
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [abs_mul, abs_of_nonneg (μ.w_nonneg ω)]
  · have hcs := finProb_cauchy_schwarz μ (fun ω => |X ω|) (fun _ => 1)
    have h1 : μ.E (fun ω => |X ω| * 1) = μ.E (fun ω => |X ω|) := by
      simp only [mul_one]
    have h2 : μ.E (fun ω => |X ω| ^ 2) = μ.E (fun ω => X ω ^ 2) := by
      simp only [sq_abs]
    have h3 : μ.E (fun _ : Ω => (1 : ℝ) ^ 2) = 1 := by
      simp only [one_pow]; exact μ.E_const 1
    rw [h1, h2, h3, mul_one] at hcs
    have hnn : 0 ≤ μ.E (fun ω => |X ω|) := μ.E_nonneg (fun ω => abs_nonneg _)
    calc μ.E (fun ω => |X ω|)
        = Real.sqrt ((μ.E (fun ω => |X ω|)) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (μ.E (fun ω => X ω ^ 2)) := Real.sqrt_le_sqrt hcs

/-- **Theorem 3 (`finProb_L2_triangle`).**
Exact finite-space `L²` Minkowski triangle inequality `‖X + Y‖_{L²} ≤ ‖X‖_{L²} + ‖Y‖_{L²}`. -/
theorem finProb_L2_triangle {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (X Y : Ω → ℝ) :
    μ.L2Norm (fun ω => X ω + Y ω) ≤ μ.L2Norm X + μ.L2Norm Y := by
  have hX2 : 0 ≤ μ.E (fun ω => X ω ^ 2) := μ.E_nonneg (fun ω => sq_nonneg _)
  have hY2 : 0 ≤ μ.E (fun ω => Y ω ^ 2) := μ.E_nonneg (fun ω => sq_nonneg _)
  have hcs := finProb_cauchy_schwarz μ X Y
  have hcross : μ.E (fun ω => X ω * Y ω) ≤ μ.L2Norm X * μ.L2Norm Y := by
    have hsq : μ.E (fun ω => X ω * Y ω) ^ 2 ≤ (μ.L2Norm X * μ.L2Norm Y) ^ 2 := by
      unfold FinProbSpace.L2Norm
      rw [mul_pow, Real.sq_sqrt hX2, Real.sq_sqrt hY2]
      exact hcs
    have hnn : 0 ≤ μ.L2Norm X * μ.L2Norm Y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_abs (μ.E (fun ω => X ω * Y ω)), le_abs_self (μ.E (fun ω => X ω * Y ω))]
  have hexp : μ.E (fun ω => (X ω + Y ω) ^ 2) =
      μ.E (fun ω => X ω ^ 2) + 2 * μ.E (fun ω => X ω * Y ω) + μ.E (fun ω => Y ω ^ 2) := by
    have h : (fun ω => (X ω + Y ω) ^ 2) = (fun ω => X ω ^ 2 + 2 * (X ω * Y ω) + Y ω ^ 2) := by
      ext ω; ring
    rw [h, μ.E_add, μ.E_add, μ.E_const_mul]
  have hle : μ.E (fun ω => (X ω + Y ω) ^ 2) ≤ (μ.L2Norm X + μ.L2Norm Y) ^ 2 := by
    rw [hexp]
    have hsqX : (μ.L2Norm X) ^ 2 = μ.E (fun ω => X ω ^ 2) := Real.sq_sqrt hX2
    have hsqY : (μ.L2Norm Y) ^ 2 = μ.E (fun ω => Y ω ^ 2) := Real.sq_sqrt hY2
    nlinarith
  have hnn : 0 ≤ μ.L2Norm X + μ.L2Norm Y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc μ.L2Norm (fun ω => X ω + Y ω)
      = Real.sqrt (μ.E (fun ω => (X ω + Y ω) ^ 2)) := rfl
    _ ≤ Real.sqrt ((μ.L2Norm X + μ.L2Norm Y) ^ 2) := Real.sqrt_le_sqrt hle
    _ = μ.L2Norm X + μ.L2Norm Y := Real.sqrt_sq hnn

/-- **Theorem 4 (`law_of_total_expectation`).**
Exact finite Law of Total Expectation (tower property): `𝔼[𝔼[X | π]] = 𝔼[X]` for any
finite partition map `π : Ω → ι`. -/
theorem law_of_total_expectation {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : FinProbSpace Ω) (π : Ω → ι) (X : Ω → ℝ) :
    μ.E (fun ω => μ.condExp π X (π ω)) = μ.E X := by
  unfold FinProbSpace.E
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (Finset.univ : Finset ι))
        (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (Finset.univ : Finset ι))
        (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hconst : ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * μ.condExp π X (π ω) =
      μ.fiberProb π i * μ.condExp π X i := by
    unfold FinProbSpace.fiberProb
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    rw [(Finset.mem_filter.mp hω).2]
  rw [hconst, μ.fiberProb_mul_condExp]

/-- **Theorem 5 (`law_of_total_variance`).**
Exact finite Law of Total Variance: `Var(X) = 𝔼[Var(X | π)] + Var(𝔼[X | π])` for any
finite probability space `μ` and finite partition map `π : Ω → ι` (zero-mass fibers handled
exactly). -/
theorem law_of_total_variance {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : FinProbSpace Ω) (π : Ω → ι) (X : Ω → ℝ) :
    μ.Var X =
      μ.E (fun ω => μ.condVar π X (π ω)) + μ.Var (fun ω => μ.condExp π X (π ω)) := by
  have htower := law_of_total_expectation μ π X
  set ex := μ.E X
  unfold FinProbSpace.Var
  rw [htower]
  unfold FinProbSpace.E
  change (∑ ω : Ω, μ.w ω * (X ω - ex) ^ 2) =
    (∑ ω : Ω, μ.w ω * μ.condVar π X (π ω)) +
    (∑ ω : Ω, μ.w ω * (μ.condExp π X (π ω) - ex) ^ 2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (Finset.univ : Finset ι))
        (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (Finset.univ : Finset ι))
        (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (Finset.univ : Finset ι))
        (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  set m := μ.condExp π X i
  have hsplit : ∀ ω ∈ Finset.univ.filter (fun ω => π ω = i),
      μ.w ω * (X ω - ex) ^ 2 =
        μ.w ω * (X ω - m) ^ 2 +
        2 * (m - ex) * (μ.w ω * X ω - μ.w ω * m) +
        μ.w ω * (m - ex) ^ 2 := by
    intro ω _; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross : ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i),
      2 * (m - ex) * (μ.w ω * X ω - μ.w ω * m) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hbal : (∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * X ω) -
        μ.fiberProb π i * m = 0 := by
      rw [← μ.fiberProb_mul_condExp π X i]; ring
    change 2 * (m - ex) *
      ((∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * X ω) - μ.fiberProb π i * m) = 0
    rw [hbal, mul_zero]
  rw [hcross, add_zero]
  have hvar1 : ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * (X ω - m) ^ 2 =
      ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * μ.condVar π X (π ω) := by
    rw [← μ.fiberProb_mul_condVar π X i]
    unfold FinProbSpace.fiberProb
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    rw [(Finset.mem_filter.mp hω).2]
  have hvar2 : ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * (m - ex) ^ 2 =
      ∑ ω ∈ Finset.univ.filter (fun ω => π ω = i), μ.w ω * (μ.condExp π X (π ω) - ex) ^ 2 := by
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    rw [(Finset.mem_filter.mp hω).2]
  rw [hvar1, hvar2]

/-- **Theorem 6 (`L2_lipschitz_expectation_bound`).**
Exact finite `L²` projection-residual / `1`-Wasserstein Lipschitz transfer (core of Theorem C0 (3)):
if `𝔼[(X - Y)²] ≤ ε²` (`ε ≥ 0`) and `g` is `L`-Lipschitz (`L ≥ 0`), then
`|𝔼[g(X)] - 𝔼[g(Y)]| ≤ L ε`. -/
theorem L2_lipschitz_expectation_bound {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (X Y : Ω → ℝ) (g : ℝ → ℝ) (L ε : ℝ)
    (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hg : ∀ a b : ℝ, |g a - g b| ≤ L * |a - b|)
    (hL2 : μ.E (fun ω => (X ω - Y ω) ^ 2) ≤ ε ^ 2) :
    |μ.E (fun ω => g (X ω)) - μ.E (fun ω => g (Y ω))| ≤ L * ε := by
  have hdiff : μ.E (fun ω => g (X ω)) - μ.E (fun ω => g (Y ω)) =
      μ.E (fun ω => g (X ω) - g (Y ω)) := (μ.E_sub _ _).symm
  rw [hdiff]
  have h1 := (finProb_L1_le_L2 μ (fun ω => g (X ω) - g (Y ω))).1
  have h2 : μ.E (fun ω => |g (X ω) - g (Y ω)|) ≤ L * μ.E (fun ω => |X ω - Y ω|) := by
    rw [← μ.E_const_mul]
    exact μ.E_mono (fun ω => hg (X ω) (Y ω))
  have h3 := (finProb_L1_le_L2 μ (fun ω => X ω - Y ω)).2
  have h4 : μ.L2Norm (fun ω => X ω - Y ω) ≤ ε := by
    unfold FinProbSpace.L2Norm
    calc Real.sqrt (μ.E (fun ω => (X ω - Y ω) ^ 2))
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hL2
      _ = ε := Real.sqrt_sq hε
  calc |μ.E (fun ω => g (X ω) - g (Y ω))|
      ≤ μ.E (fun ω => |g (X ω) - g (Y ω)|) := h1
    _ ≤ L * μ.E (fun ω => |X ω - Y ω|) := h2
    _ ≤ L * μ.L2Norm (fun ω => X ω - Y ω) := mul_le_mul_of_nonneg_left h3 hL
    _ ≤ L * ε := mul_le_mul_of_nonneg_left h4 hL

/-- **Theorem 7 (`variance_sqrt_sandwich`).**
Exact finite standard-deviation / variance sandwich (core of Theorem C0 (2)):
`|√Var(X) - √Var(Y)| ≤ ‖X - Y‖_{L²}`. -/
theorem variance_sqrt_sandwich {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (X Y : Ω → ℝ) :
    |Real.sqrt (μ.Var X) - Real.sqrt (μ.Var Y)| ≤ μ.L2Norm (fun ω => X ω - Y ω) := by
  have h_one_side : ∀ U V : Ω → ℝ,
      Real.sqrt (μ.Var U) - Real.sqrt (μ.Var V) ≤ μ.L2Norm (fun ω => U ω - V ω) := by
    intro U V
    have hsplit : (fun ω => U ω - μ.E U) =
        (fun ω => (V ω - μ.E V) + ((U ω - V ω) - μ.E (fun ω' => U ω' - V ω'))) := by
      ext ω
      rw [μ.E_sub]
      ring
    have htri : μ.L2Norm (fun ω => U ω - μ.E U) ≤
        μ.L2Norm (fun ω => V ω - μ.E V) +
        μ.L2Norm (fun ω => (U ω - V ω) - μ.E (fun ω' => U ω' - V ω')) := by
      rw [hsplit]
      exact finProb_L2_triangle μ _ _
    have hvar_le : μ.Var (fun ω => U ω - V ω) ≤ μ.E (fun ω => (U ω - V ω) ^ 2) := by
      rw [μ.Var_eq_E_sq_sub_sq_E]
      nlinarith [sq_nonneg (μ.E (fun ω => U ω - V ω))]
    have hnorm_le : μ.L2Norm (fun ω => (U ω - V ω) - μ.E (fun ω' => U ω' - V ω')) ≤
        μ.L2Norm (fun ω => U ω - V ω) := Real.sqrt_le_sqrt hvar_le
    change μ.L2Norm (fun ω => U ω - μ.E U) - μ.L2Norm (fun ω => V ω - μ.E V) ≤
      μ.L2Norm (fun ω => U ω - V ω)
    linarith
  have hsymm : μ.L2Norm (fun ω => Y ω - X ω) = μ.L2Norm (fun ω => X ω - Y ω) := by
    unfold FinProbSpace.L2Norm
    congr 1
    unfold FinProbSpace.E
    refine Finset.sum_congr rfl (fun ω _ => by ring)
  rw [abs_le]
  constructor
  · have h2 := h_one_side Y X
    rw [hsymm] at h2
    linarith
  · exact h_one_side X Y

/-- **Theorem 8 (`raw_variance_transfer_bound`).**
Exact finite raw variance transfer bound (direct algebraic engine of Theorem C0 eq. (2243)):
`|Var(X) - Var(Y)| ≤ ‖X - Y‖_{L²} (√Var(X) + √Var(Y))`. -/
theorem raw_variance_transfer_bound {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (X Y : Ω → ℝ) :
    |μ.Var X - μ.Var Y| ≤
      μ.L2Norm (fun ω => X ω - Y ω) * (Real.sqrt (μ.Var X) + Real.sqrt (μ.Var Y)) := by
  have hfac : μ.Var X - μ.Var Y =
      (Real.sqrt (μ.Var X) - Real.sqrt (μ.Var Y)) *
      (Real.sqrt (μ.Var X) + Real.sqrt (μ.Var Y)) := by
    have hX := Real.sq_sqrt (μ.Var_nonneg X)
    have hY := Real.sq_sqrt (μ.Var_nonneg Y)
    nlinarith
  have hsum_nn : 0 ≤ Real.sqrt (μ.Var X) + Real.sqrt (μ.Var Y) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
  exact mul_le_mul_of_nonneg_right (variance_sqrt_sandwich μ X Y) hsum_nn


/-! ===========================================================================
    SECTION 2: Section 10.7 Configuration-Model Second-Moment & Typical-Degree Core
    (Paper II, `lem:L7-loop-switch`, `lem:L7-irreg-2nd` / B2.1, `prop:L7-vertical-branch` / B3)
    =========================================================================== -/

/-- The `r`-th elementary symmetric polynomial `e_r(x) = ∑_{|S| = r} ∏_{v ∈ S} x_v`
on `Fin N`. -/
def elemSymm {N : ℕ} (r : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ∏ v ∈ S, x v

private lemma elemSymm_smoothing_step {N : ℕ} (r : ℕ) (x : Fin N → ℝ) (i j : Fin N) (μ : ℝ)
    (hx : ∀ v, 0 ≤ x v) (hi : x i < μ) (hj : μ < x j) :
    elemSymm r x ≤
      elemSymm r (Function.update (Function.update x i μ) j (x i + x j - μ)) := by
  have hij : i ≠ j := by
    intro h; subst h; linarith
  set x' : Fin N → ℝ := Function.update (Function.update x i μ) j (x i + x j - μ)
  have hx'i : x' i = μ := by
    simp [x', hij]
  have hx'j : x' j = x i + x j - μ := by
    simp [x']
  have hx'other : ∀ v, v ≠ i → v ≠ j → x' v = x v := by
    intro v hvi hvj
    simp [x', hvi, hvj]
  set P := (Finset.univ : Finset (Fin N)).powersetCard r
  -- Split P by membership of i, then each half by membership of j
  have hsplit_sum : ∀ y : Fin N → ℝ,
      elemSymm r y =
        (∑ S ∈ P.filter (fun S => i ∉ S ∧ j ∉ S), ∏ v ∈ S, y v) +
        (∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∉ S), ∏ v ∈ S, y v) +
        (∑ S ∈ P.filter (fun S => i ∉ S ∧ j ∈ S), ∏ v ∈ S, y v) +
        (∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∈ S), ∏ v ∈ S, y v) := by
    intro y
    unfold elemSymm
    have h1 := (Finset.sum_filter_add_sum_filter_not P (fun S => i ∈ S)
      (fun S => ∏ v ∈ S, y v)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun S => i ∈ S))
      (fun S => j ∈ S) (fun S => ∏ v ∈ S, y v)).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun S => i ∉ S))
      (fun S => j ∈ S) (fun S => ∏ v ∈ S, y v)).symm
    simp only [Finset.filter_filter] at h2 h3
    have hf1 : P.filter (fun S => i ∉ S ∧ j ∉ S) = P.filter (fun S => ¬i ∈ S ∧ ¬j ∈ S) := rfl
    have hf2 : P.filter (fun S => i ∈ S ∧ j ∉ S) = P.filter (fun S => i ∈ S ∧ ¬j ∈ S) := rfl
    have hf3 : P.filter (fun S => i ∉ S ∧ j ∈ S) = P.filter (fun S => ¬i ∈ S ∧ j ∈ S) := rfl
    rw [hf1, hf2, hf3]
    linarith
  rw [hsplit_sum x, hsplit_sum x']
  -- Term 00: identical since neither i nor j lies in S
  have h00 : ∑ S ∈ P.filter (fun S => i ∉ S ∧ j ∉ S), ∏ v ∈ S, x v =
      ∑ S ∈ P.filter (fun S => i ∉ S ∧ j ∉ S), ∏ v ∈ S, x' v := by
    refine Finset.sum_congr rfl (fun S hS => Finset.prod_congr rfl (fun v hv => ?_))
    have hmem := (Finset.mem_filter.mp hS).2
    have hvi : v ≠ i := fun h => hmem.1 (h ▸ hv)
    have hvj : v ≠ j := fun h => hmem.2 (h ▸ hv)
    exact (hx'other v hvi hvj).symm
  -- Terms 10 + 01: bijection S ↦ insert j (S.erase i) pairs them with sum (y i + y j) * ∏_{S \ {i}}
  have h10_01 : ∀ y : Fin N → ℝ,
      (∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∉ S), ∏ v ∈ S, y v) +
      (∑ S ∈ P.filter (fun S => i ∉ S ∧ j ∈ S), ∏ v ∈ S, y v) =
      (y i + y j) * ∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∉ S), ∏ v ∈ S.erase i, y v := by
    intro y
    have hbij : ∑ S ∈ P.filter (fun S => i ∉ S ∧ j ∈ S), ∏ v ∈ S, y v =
        ∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∉ S), ∏ v ∈ insert j (S.erase i), y v := by
      symm
      refine Finset.sum_bij (fun S _ => insert j (S.erase i)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSP, hiS, hjS⟩
        rcases Finset.mem_powersetCard.mp hSP with ⟨_, hcard⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
        · have hj_not : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hiS]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
          omega
        · simp [hij]
        · exact Finset.mem_insert_self j _
      · intro S₁ hS₁ S₂ hS₂ heq
        rcases Finset.mem_filter.mp hS₁ with ⟨_, hi₁, hj₁⟩
        rcases Finset.mem_filter.mp hS₂ with ⟨_, hi₂, hj₂⟩
        have herase : S₁.erase i = S₂.erase i := by
          have hj₁' : j ∉ S₁.erase i := fun h => hj₁ (Finset.mem_of_mem_erase h)
          have hj₂' : j ∉ S₂.erase i := fun h => hj₂ (Finset.mem_of_mem_erase h)
          have h1 := congrArg (fun T => T.erase j) heq
          simpa [Finset.erase_insert hj₁', Finset.erase_insert hj₂'] using h1
        have h1 := congrArg (fun T => insert i T) herase
        simpa [Finset.insert_erase hi₁, Finset.insert_erase hi₂] using h1
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTP, hiT, hjT⟩
        rcases Finset.mem_powersetCard.mp hTP with ⟨_, hcard⟩
        refine ⟨insert i (T.erase j), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
          · have hi_not : i ∉ T.erase j := fun h => hiT (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hjT]
            have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j, hjT⟩
            omega
          · exact Finset.mem_insert_self i _
          · simp [hij.symm]
        · have hi_not : i ∉ T.erase j := fun h => hiT (Finset.mem_of_mem_erase h)
          rw [Finset.erase_insert hi_not, Finset.insert_erase hjT]
    rw [hbij, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rcases Finset.mem_filter.mp hS with ⟨_, hiS, hjS⟩
    have hj_not : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
    rw [← Finset.mul_prod_erase S y hiS, Finset.prod_insert hj_not]
    ring
  have hmid : (∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∉ S), ∏ v ∈ S, x v) +
      (∑ S ∈ P.filter (fun S => i ∉ S ∧ j ∈ S), ∏ v ∈ S, x v) =
      (∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∉ S), ∏ v ∈ S, x' v) +
      (∑ S ∈ P.filter (fun S => i ∉ S ∧ j ∈ S), ∏ v ∈ S, x' v) := by
    rw [h10_01 x, h10_01 x']
    have hsum_ij : x i + x j = x' i + x' j := by rw [hx'i, hx'j]; ring
    rw [hsum_ij]
    congr 1
    refine Finset.sum_congr rfl (fun S hS => Finset.prod_congr rfl (fun v hv => ?_))
    rcases Finset.mem_filter.mp hS with ⟨_, _, hjS⟩
    have hvi : v ≠ i := (Finset.mem_erase.mp hv).1
    have hvj : v ≠ j := fun h => hjS (h ▸ Finset.mem_of_mem_erase hv)
    exact (hx'other v hvi hvj).symm
  -- Term 11: strictly improves since x' i * x' j - x i * x j = (μ - x i)(x j - μ) > 0
  have h11 : ∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∈ S), ∏ v ∈ S, x v ≤
      ∑ S ∈ P.filter (fun S => i ∈ S ∧ j ∈ S), ∏ v ∈ S, x' v := by
    refine Finset.sum_le_sum (fun S hS => ?_)
    rcases Finset.mem_filter.mp hS with ⟨_, hiS, hjS⟩
    have hj_in : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
    have hfac : ∀ y : Fin N → ℝ,
        ∏ v ∈ S, y v = (y i * y j) * ∏ v ∈ (S.erase i).erase j, y v := by
      intro y
      rw [← Finset.mul_prod_erase S y hiS, ← Finset.mul_prod_erase (S.erase i) y hj_in]
      ring
    rw [hfac x, hfac x']
    have hrest : ∏ v ∈ (S.erase i).erase j, x' v = ∏ v ∈ (S.erase i).erase j, x v := by
      refine Finset.prod_congr rfl (fun v hv => ?_)
      have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
      have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
      exact hx'other v hvi hvj
    rw [hrest]
    have hprod_nn : 0 ≤ ∏ v ∈ (S.erase i).erase j, x v :=
      Finset.prod_nonneg (fun v _ => hx v)
    have hij_le : x i * x j ≤ x' i * x' j := by
      rw [hx'i, hx'j]
      nlinarith
    exact mul_le_mul_of_nonneg_right hij_le hprod_nn
  linarith

/-- **Theorem 9 (`elemSymm_mean_le_pow_mean`).**
Full general Maclaurin inequality for all `N, r : ℕ` and nonnegative `x : Fin N → ℝ`:
`e_r(x) ≤ C(N, r) * ((∑_v x_v) / N)^r` (for `N > 0`, `e_r(x) / C(N, r) ≤ (e_1(x) / N)^r`).
Proved directly by finite two-variable smoothing induction on `#{v : x_v ≠ mean(x)}`. -/
theorem elemSymm_mean_le_pow_mean {N : ℕ} (hN : 0 < N) (r : ℕ) (x : Fin N → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    elemSymm r x ≤ (N.choose r : ℝ) * ((∑ v : Fin N, x v) / (N : ℝ)) ^ r := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmain : ∀ k : ℕ, ∀ y : Fin N → ℝ, (∀ v, 0 ≤ y v) →
      (Finset.univ.filter (fun v : Fin N => y v ≠ (∑ u : Fin N, y u) / (N : ℝ))).card ≤ k →
      elemSymm r y ≤ (N.choose r : ℝ) * ((∑ u : Fin N, y u) / (N : ℝ)) ^ r := by
    intro k
    induction k with
    | zero =>
      intro y _ hk
      have hcard0 : (Finset.univ.filter
          (fun v : Fin N => y v ≠ (∑ u : Fin N, y u) / (N : ℝ))).card = 0 :=
        Nat.eq_zero_of_le_zero hk
      have hall : ∀ v : Fin N, y v = (∑ u : Fin N, y u) / (N : ℝ) := by
        intro v
        by_contra hne
        have hmem : v ∈ Finset.univ.filter
            (fun v : Fin N => y v ≠ (∑ u : Fin N, y u) / (N : ℝ)) := by simp [hne]
        exact Finset.notMem_empty v (Finset.card_eq_zero.mp hcard0 ▸ hmem)
      unfold elemSymm
      calc ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ∏ v ∈ S, y v
          = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
              ((∑ u : Fin N, y u) / (N : ℝ)) ^ r := by
            refine Finset.sum_congr rfl (fun S hS => ?_)
            rw [Finset.prod_congr rfl (fun v _ => hall v), Finset.prod_const,
              (Finset.mem_powersetCard.mp hS).2]
        _ = (N.choose r : ℝ) * ((∑ u : Fin N, y u) / (N : ℝ)) ^ r := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ ≤ (N.choose r : ℝ) * ((∑ u : Fin N, y u) / (N : ℝ)) ^ r := le_rfl
    | succ k ih =>
      intro y hy hk
      set μ := (∑ u : Fin N, y u) / (N : ℝ)
      set bad := Finset.univ.filter (fun v : Fin N => y v ≠ μ)
      by_cases hle : bad.card ≤ k
      · exact ih y hy hle
      · have hpos_bad : 0 < bad.card := by omega
        have hsum_zero : ∑ v : Fin N, (y v - μ) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hmul : (N : ℝ) * μ = ∑ u : Fin N, y u := mul_div_cancel₀ _ (ne_of_gt hNpos)
          linarith
        -- Existence of i with y i < μ
        have hex_lt : ∃ i : Fin N, y i < μ := by
          by_contra hno
          have hge : ∀ v : Fin N, 0 ≤ y v - μ := by
            intro v
            have hv : ¬ y v < μ := fun h => hno ⟨v, h⟩
            linarith
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hge v)).mp hsum_zero
          rcases Finset.card_pos.mp hpos_bad with ⟨v, hv⟩
          have hne : y v ≠ μ := (Finset.mem_filter.mp hv).2
          have heq : y v - μ = 0 := hall0 v (Finset.mem_univ v)
          exact hne (sub_eq_zero.mp heq)
        -- Existence of j with μ < y j
        have hex_gt : ∃ j : Fin N, μ < y j := by
          by_contra hno
          have hle' : ∀ v : Fin N, 0 ≤ μ - y v := by
            intro v
            have hv : ¬ μ < y v := fun h => hno ⟨v, h⟩
            linarith
          have hsum_neg : ∑ v : Fin N, (μ - y v) = 0 := by
            have h : ∑ v : Fin N, (μ - y v) = -(∑ v : Fin N, (y v - μ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun _ _ => by ring)
            rw [h, hsum_zero, neg_zero]
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hle' v)).mp hsum_neg
          rcases Finset.card_pos.mp hpos_bad with ⟨v, hv⟩
          have hne : y v ≠ μ := (Finset.mem_filter.mp hv).2
          have heq : μ - y v = 0 := hall0 v (Finset.mem_univ v)
          exact hne (sub_eq_zero.mp heq).symm
        rcases hex_lt with ⟨i, hi⟩
        rcases hex_gt with ⟨j, hj⟩
        have hij : i ≠ j := by intro h; subst h; linarith
        set y' : Fin N → ℝ := Function.update (Function.update y i μ) j (y i + y j - μ)
        have hy'_nn : ∀ v, 0 ≤ y' v := by
          intro v
          by_cases hvj : v = j
          · subst hvj; simp only [y', Function.update_self]; linarith [hy i]
          · by_cases hvi : v = i
            · rw [hvi]; simp only [y', Function.update_of_ne hij, Function.update_self]
              linarith [hy i]
            · simp only [y', Function.update_of_ne hvj, Function.update_of_ne hvi]
              exact hy v
        have hsum_eq : ∑ u : Fin N, y' u = ∑ u : Fin N, y u := by
          have hpair : ∀ f : Fin N → ℝ,
              ∑ u : Fin N, f u = f i + f j + ∑ u ∈ (Finset.univ.erase i).erase j, f u := by
            intro f
            have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
              ← Finset.add_sum_erase _ f hj_in]
            ring
          rw [hpair y', hpair y]
          have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, y' u =
              ∑ u ∈ (Finset.univ.erase i).erase j, y u := by
            refine Finset.sum_congr rfl (fun u hu => ?_)
            have huj : u ≠ j := (Finset.mem_erase.mp hu).1
            have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
            simp [y', huj, hui]
          rw [hrest]
          simp only [y', Function.update_self, Function.update_of_ne hij]
          ring
        have hμ_eq : (∑ u : Fin N, y' u) / (N : ℝ) = μ := by rw [hsum_eq]
        have hsub : Finset.univ.filter (fun v : Fin N => y' v ≠ μ) ⊂ bad := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro v hv
            have hne : y' v ≠ μ := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
            by_cases hvj : v = j
            · subst hvj; exact ne_of_gt hj
            · by_cases hvi : v = i
              · subst hvi; simp [y', hij] at hne
              · simpa [y', hvj, hvi] using hne
          · intro heq
            have hi_in : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ne_of_lt hi⟩
            rw [← heq] at hi_in
            have hne : y' i ≠ μ := (Finset.mem_filter.mp hi_in).2
            simp [y', hij] at hne
        have hcard_lt : (Finset.univ.filter
            (fun v : Fin N => y' v ≠ (∑ u : Fin N, y' u) / (N : ℝ))).card ≤ k := by
          rw [hμ_eq]
          have hlt := Finset.card_lt_card hsub
          omega
        have hstep := elemSymm_smoothing_step r y i j μ hy hi hj
        have hih := ih y' hy'_nn hcard_lt
        rw [hsum_eq] at hih
        exact le_trans hstep hih
  exact hmain (Finset.univ.filter (fun v : Fin N => x v ≠ (∑ u : Fin N, x u) / (N : ℝ))).card
    x hx le_rfl

/-- Exact uniform-`k`-subset degree factor `𝔼_U[∏_{v ∈ U} D_v⁻¹ ∏_{v ∉ U} (1 - D_v⁻¹)]`
appearing in `widehat{T}_j(D)` (`paper.tex` eq. (2611)). -/
noncomputable def cmDegFactor {N : ℕ} (D : Fin N → ℝ) (k : ℕ) : ℝ :=
  (1 / (N.choose k : ℝ)) *
    ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      (∏ v ∈ U, (1 / D v)) * (∏ v ∈ Uᶜ, (1 - 1 / D v))

/-- Regular evaluation `d^{-k} (1 - 1/d)^{N - k}` of the degree factor (`paper.tex` eq. (2615)). -/
noncomputable def cmDegFactorReg (d : ℝ) (N k : ℕ) : ℝ :=
  (1 / d) ^ k * (1 - 1 / d) ^ (N - k)

/-- **Theorem 10 (`cm_degFactor_eq_elemSymm`).**
Exact finite parallel-copy configuration-model factorial/elementary-symmetric decomposition
(`paper.tex` line 2640):
`cmDegFactor D k = (∏_v D_v⁻¹) * e_{N - k}(D_v - 1) / C(N, N - k)`. -/
theorem cm_degFactor_eq_elemSymm {N : ℕ} (D : Fin N → ℝ) (k : ℕ) (hk : k ≤ N)
    (hD : ∀ v, D v ≠ 0) :
    cmDegFactor D k =
      (∏ v : Fin N, (1 / D v)) * (elemSymm (N - k) (fun v => D v - 1) / (N.choose (N - k) : ℝ)) := by
  unfold cmDegFactor elemSymm
  rw [Nat.choose_symm hk]
  have hterm : ∀ U : Finset (Fin N),
      (∏ v ∈ U, (1 / D v)) * (∏ v ∈ Uᶜ, (1 - 1 / D v)) =
        (∏ v : Fin N, (1 / D v)) * (∏ v ∈ Uᶜ, (D v - 1)) := by
    intro U
    have h1 : ∀ v : Fin N, 1 - 1 / D v = (1 / D v) * (D v - 1) := by
      intro v; field_simp [hD v]
    have h2 : ∏ v ∈ Uᶜ, (1 - 1 / D v) = (∏ v ∈ Uᶜ, (1 / D v)) * (∏ v ∈ Uᶜ, (D v - 1)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun v _ => h1 v)
    rw [h2, ← mul_assoc]
    have hsplit : (∏ v ∈ U, (1 / D v)) * (∏ v ∈ Uᶜ, (1 / D v)) = ∏ v : Fin N, (1 / D v) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit]
  have hsum_eq : ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      (∏ v ∈ U, (1 / D v)) * (∏ v ∈ Uᶜ, (1 - 1 / D v)) =
      (∏ v : Fin N, (1 / D v)) *
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - k), ∏ v ∈ S, (D v - 1) := by
    rw [Finset.sum_congr rfl (fun U _ => hterm U), ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun U _ => Uᶜ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro U hU
      have hcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    · intro U₁ _ U₂ _ heq
      exact compl_injective heq
    · intro S hS
      have hcard : S.card = N - k := (Finset.mem_powersetCard.mp hS).2
      refine ⟨Sᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, compl_compl S⟩
      rw [Finset.card_compl, Fintype.card_fin, hcard]
      omega
  rw [hsum_eq]
  ring

/-- Real falling factorial `(x)_r = ∏_{i = 0}^{r - 1} (x - i)` (supports arbitrary real `x`,
matching Paper II line 2613 "even when `d` is non-integral"). -/
def rfact (x : ℝ) (r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range r, (x - (i : ℝ))

private lemma rfact_add (x : ℝ) (a b : ℕ) :
    rfact x (a + b) = rfact x a * rfact (x - (a : ℝ)) b := by
  unfold rfact
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  push_cast
  ring

private lemma rfact_natCast_mul_fact (n r : ℕ) (hr : r ≤ n) :
    rfact (n : ℝ) r * ((n - r).factorial : ℝ) = (n.factorial : ℝ) := by
  induction r with
  | zero => simp [rfact]
  | succ r ih =>
    have hr' : r ≤ n := Nat.le_of_succ_le hr
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    rw [rfact, Finset.prod_range_succ, ← rfact]
    have hfac : ((n - r).factorial : ℝ) = ((n : ℝ) - (r : ℝ)) * ((n - (r + 1)).factorial : ℝ) := by
      rw [hsub, Nat.factorial_succ, Nat.cast_mul]
      have hcast : (((n - (r + 1) + 1 : ℕ) : ℝ)) = (n : ℝ) - (r : ℝ) := by
        have h1 : n - (r + 1) + 1 + r = n := by omega
        have h2 : ((n - (r + 1) + 1 : ℕ) : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast h1
        linarith
      rw [hcast]
    calc (rfact (n : ℝ) r * ((n : ℝ) - (r : ℝ))) * ((n - (r + 1)).factorial : ℝ)
        = rfact (n : ℝ) r * (((n : ℝ) - (r : ℝ)) * ((n - (r + 1)).factorial : ℝ)) := by ring
      _ = rfact (n : ℝ) r * ((n - r).factorial : ℝ) := by rw [hfac]
      _ = (n.factorial : ℝ) := ih hr'

/-- Common combinatorial prefactor of `T̂_j(D)` and `T̂_j^reg` (`paper.tex` eq. (2611), (2615)). -/
noncomputable def cmCombPrefactor (m h : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  let N := m * h
  let t := (m : ℝ) * d
  (rfact (m : ℝ) j ^ 2 / ((j.factorial : ℝ) * rfact (N : ℝ) (j * h))) *
    (rfact t (2 * m - j) / rfact t m ^ 2) *
    (rfact ((N : ℝ) * d) N ^ 2 / rfact ((N : ℝ) * d) (2 * N - j * h))

/-- Exact configuration-model occurrence second-moment summand `T̂_j(D)` (`paper.tex` eq. (2611)). -/
noncomputable def cmTHat (m h : ℕ) (d : ℝ) (D : Fin (m * h) → ℝ) (j : ℕ) : ℝ :=
  cmCombPrefactor m h d j * cmDegFactor D (j * h)

/-- Regular evaluation `T̂_j^reg` (`paper.tex` eq. (2615)). -/
noncomputable def cmTHatReg (m h : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  cmCombPrefactor m h d j * cmDegFactorReg d (m * h) (j * h)

/-- **Theorem 11 (`cm_T_hat_maclaurin_le`).**
Exact multiplicative Maclaurin inequality of `lem:L7-irreg-2nd` eq. (2627):
`T̂_j(D) * T̂_m^reg ≤ T̂_j^reg * T̂_m(D)` for every `0 ≤ j ≤ m`, `N = m * h > 0`, and degree
sequence `D : Fin (m * h) → ℝ` with `D v ≥ 1` and average `d = (1/N) ∑ D_v > 1` (assuming the
common combinatorial prefactors are nonnegative, which holds whenever `t ≥ 2m - j` and
`Nd ≥ 2N - jh`). -/
theorem cm_T_hat_maclaurin_le {m h : ℕ} (hN : 0 < m * h) (d : ℝ) (D : Fin (m * h) → ℝ)
    (j : ℕ) (hj : j ≤ m)
    (hd : 1 < d) (hD1 : ∀ v, 1 ≤ D v)
    (hmean : (∑ v : Fin (m * h), D v) / ((m * h : ℕ) : ℝ) = d)
    (hpref_j : 0 ≤ cmCombPrefactor m h d j)
    (hpref_m : 0 ≤ cmCombPrefactor m h d m) :
    cmTHat m h d D j * cmTHatReg m h d m ≤ cmTHatReg m h d j * cmTHat m h d D m := by
  have hjk : j * h ≤ m * h := Nat.mul_le_mul_right h hj
  have hDne : ∀ v : Fin (m * h), D v ≠ 0 := fun v => by linarith [hD1 v]
  have hdne : d ≠ 0 := by linarith
  have hNpos : (0 : ℝ) < ((m * h : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have hch_pos : (0 : ℝ) < ((m * h).choose (m * h - j * h) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le (m * h) (j * h)))
  -- Compute degree factor at k = j * h and k = m * h
  have hdeg_j := cm_degFactor_eq_elemSymm D (j * h) hjk hDne
  have hdeg_m : cmDegFactor D (m * h) = ∏ v : Fin (m * h), (1 / D v) := by
    rw [cm_degFactor_eq_elemSymm D (m * h) le_rfl hDne, Nat.sub_self]
    simp [elemSymm]
  have hreg_m : cmDegFactorReg d (m * h) (m * h) = (1 / d) ^ (m * h) := by
    simp [cmDegFactorReg]
  have hreg_j : cmDegFactorReg d (m * h) (j * h) =
      (1 / d) ^ (m * h) * (d - 1) ^ (m * h - j * h) := by
    unfold cmDegFactorReg
    have hsplit : (1 / d) ^ (m * h) = (1 / d) ^ (j * h) * (1 / d) ^ (m * h - j * h) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    have h1 : 1 - 1 / d = (1 / d) * (d - 1) := by field_simp [hdne]
    rw [h1, mul_pow, ← mul_assoc, ← hsplit]
  -- Apply Maclaurin inequality to x_v = D_v - 1 ≥ 0 (which has mean d - 1)
  have hmean_x : (∑ v : Fin (m * h), (D v - 1)) / ((m * h : ℕ) : ℝ) = d - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_div, hmean, div_self (ne_of_gt hNpos)]
  have hmac := elemSymm_mean_le_pow_mean hN (m * h - j * h) (fun v => D v - 1)
    (fun v => by linarith [hD1 v])
  rw [hmean_x] at hmac
  have hdiv_mac : elemSymm (m * h - j * h) (fun v => D v - 1) /
      ((m * h).choose (m * h - j * h) : ℝ) ≤ (d - 1) ^ (m * h - j * h) :=
    (div_le_iff₀ hch_pos).mpr (by linarith)
  have hprod_nn : 0 ≤ ∏ v : Fin (m * h), (1 / D v) :=
    Finset.prod_nonneg (fun v _ => by have := hD1 v; positivity)
  have hdN_nn : 0 ≤ (1 / d) ^ (m * h) := by positivity
  -- Assemble the multiplicative inequality
  unfold cmTHat cmTHatReg
  have hlhs : cmCombPrefactor m h d j * cmDegFactor D (j * h) *
      (cmCombPrefactor m h d m * cmDegFactorReg d (m * h) (m * h)) =
      (cmCombPrefactor m h d j * cmCombPrefactor m h d m * (1 / d) ^ (m * h) *
        ∏ v : Fin (m * h), (1 / D v)) *
      (elemSymm (m * h - j * h) (fun v => D v - 1) / ((m * h).choose (m * h - j * h) : ℝ)) := by
    rw [hdeg_j, hreg_m]; ring
  have hrhs : cmCombPrefactor m h d j * cmDegFactorReg d (m * h) (j * h) *
      (cmCombPrefactor m h d m * cmDegFactor D (m * h)) =
      (cmCombPrefactor m h d j * cmCombPrefactor m h d m * (1 / d) ^ (m * h) *
        ∏ v : Fin (m * h), (1 / D v)) *
      (d - 1) ^ (m * h - j * h) := by
    rw [hreg_j, hdeg_m]; ring
  rw [hlhs, hrhs]
  have hcoef_nn : 0 ≤ cmCombPrefactor m h d j * cmCombPrefactor m h d m *
      (1 / d) ^ (m * h) * ∏ v : Fin (m * h), (1 / D v) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hpref_j hpref_m) hdN_nn) hprod_nn
  exact mul_le_mul_of_nonneg_left hdiv_mac hcoef_nn

/-- **Theorem 12 (`cm_near_diagonal_regular_ratio`).**
Exact near-diagonal regular ratio formula of `lem:L7-irreg-2nd` eq. (2653), valid for arbitrary
real `d > 1` and `0 ≤ k ≤ m`:
`T̂_{m - k}^reg / T̂_m^reg = C(m, k) * ((hk)! / k!) * (d - 1)^{hk} * ((d - 1) m)_k / ((d - 1) N)_{hk}`. -/
theorem cm_near_diagonal_regular_ratio (m h k : ℕ) (d : ℝ)
    (hk : k ≤ m) (hd : 1 < d)
    (htm : rfact ((m : ℝ) * d) m ≠ 0)
    (hNdN : rfact (((m * h : ℕ) : ℝ) * d) (m * h) ≠ 0)
    (hNd_hk : rfact ((d - 1) * ((m * h : ℕ) : ℝ)) (h * k) ≠ 0) :
    cmTHatReg m h d (m - k) / cmTHatReg m h d m =
      ((m.choose k : ℝ) * (((h * k).factorial : ℝ) / (k.factorial : ℝ))) *
      ((d - 1) ^ (h * k) * rfact ((d - 1) * (m : ℝ)) k /
        rfact ((d - 1) * ((m * h : ℕ) : ℝ)) (h * k)) := by
  set N := m * h
  have hjk : (m - k) * h ≤ N := Nat.mul_le_mul_right h (Nat.sub_le m k)
  have hsub_hk : N - (m - k) * h = h * k := by
    have : (m - k) * h + k * h = m * h := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk]
    have hcomm : k * h = h * k := Nat.mul_comm k h
    omega
  have h2m : 2 * m - (m - k) = m + k := by omega
  have h2N : 2 * N - (m - k) * h = N + h * k := by omega
  have hdne : d ≠ 0 := by linarith
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf_ne : ((m - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hNf_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hhkf_ne : ((h * k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (h * k))
  -- Falling-factorial simplifications
  have hrm_m : rfact (m : ℝ) m = (m.factorial : ℝ) := by
    have h := rfact_natCast_mul_fact m m le_rfl
    simpa using h
  have hrN_N : rfact (N : ℝ) N = (N.factorial : ℝ) := by
    have h := rfact_natCast_mul_fact N N le_rfl
    simpa using h
  have hrm_mk : rfact (m : ℝ) (m - k) = (m.factorial : ℝ) / (k.factorial : ℝ) := by
    have h := rfact_natCast_mul_fact m (m - k) (Nat.sub_le m k)
    have hsub : m - (m - k) = k := Nat.sub_sub_self hk
    rw [hsub] at h
    exact eq_div_of_mul_eq hkf_ne h
  have hrN_mk : rfact (N : ℝ) ((m - k) * h) = (N.factorial : ℝ) / ((h * k).factorial : ℝ) := by
    have h := rfact_natCast_mul_fact N ((m - k) * h) hjk
    rw [hsub_hk] at h
    exact eq_div_of_mul_eq hhkf_ne h
  have hchoose : (m.choose k : ℝ) = (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hk
    have h' : (m.choose k : ℝ) * ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) = (m.factorial : ℝ) := by
      have : (m.choose k * k.factorial * (m - k).factorial : ℕ) = m.factorial := h
      exact_mod_cast (by linarith : m.choose k * (k.factorial * (m - k).factorial) = m.factorial)
    exact eq_div_of_mul_eq (mul_ne_zero hkf_ne hmkf_ne) h'
  have hrt_add : rfact ((m : ℝ) * d) (m + k) =
      rfact ((m : ℝ) * d) m * rfact ((d - 1) * (m : ℝ)) k := by
    rw [rfact_add]
    have h1 : (m : ℝ) * d - (m : ℝ) = (d - 1) * (m : ℝ) := by ring
    rw [h1]
  have hrNd_add : rfact ((N : ℝ) * d) (N + h * k) =
      rfact ((N : ℝ) * d) N * rfact ((d - 1) * (N : ℝ)) (h * k) := by
    rw [rfact_add]
    have h1 : (N : ℝ) * d - (N : ℝ) = (d - 1) * (N : ℝ) := by ring
    rw [h1]
  have hreg_m : cmDegFactorReg d N N = (1 / d) ^ N := by simp [cmDegFactorReg]
  have hreg_mk : cmDegFactorReg d N ((m - k) * h) = (1 / d) ^ N * (d - 1) ^ (h * k) := by
    unfold cmDegFactorReg
    rw [hsub_hk]
    have hsplit : (1 / d) ^ N = (1 / d) ^ ((m - k) * h) * (1 / d) ^ (h * k) := by
      rw [← pow_add, ← hsub_hk, Nat.add_sub_of_le hjk]
    have h1 : 1 - 1 / d = (1 / d) * (d - 1) := by field_simp [hdne]
    rw [h1, mul_pow, ← mul_assoc, ← hsplit]
  have hdN_ne : ((1 / d) ^ N : ℝ) ≠ 0 := pow_ne_zero N (one_div_ne_zero hdne)
  unfold cmTHatReg cmCombPrefactor
  change
    ((rfact (m : ℝ) (m - k) ^ 2 / (((m - k).factorial : ℝ) * rfact (N : ℝ) ((m - k) * h))) *
      (rfact ((m : ℝ) * d) (2 * m - (m - k)) / rfact ((m : ℝ) * d) m ^ 2) *
      (rfact ((N : ℝ) * d) N ^ 2 / rfact ((N : ℝ) * d) (2 * N - (m - k) * h)) *
      cmDegFactorReg d N ((m - k) * h)) /
    ((rfact (m : ℝ) m ^ 2 / ((m.factorial : ℝ) * rfact (N : ℝ) N)) *
      (rfact ((m : ℝ) * d) (2 * m - m) / rfact ((m : ℝ) * d) m ^ 2) *
      (rfact ((N : ℝ) * d) N ^ 2 / rfact ((N : ℝ) * d) (2 * N - N)) *
      cmDegFactorReg d N N) = _
  have h2m_m : 2 * m - m = m := by omega
  have h2N_N : 2 * N - N = N := by omega
  have hNdN' : rfact (d * (N : ℝ)) N ≠ 0 := by rwa [mul_comm]
  rw [h2m, h2N, h2m_m, h2N_N, hrm_m, hrN_N, hrm_mk, hrN_mk, hrt_add, hrNd_add,
    hreg_m, hreg_mk, hchoose]
  field_simp [hmf_ne, hkf_ne, hmkf_ne, hNf_ne, hhkf_ne, htm, hNdN, hNdN', hNd_hk, hdN_ne]

/-- **Theorem 13 (`cm_inv_degree_fourth_order_expansion`).**
Exact finite fourth-order degree-moment identity underlying `lem:L7-irreg-2nd` line 2638:
for any `D : Fin N → ℝ` (`N > 0`) with `D v > 1` and empirical mean `d = (1/N) ∑ D_v > 1`,
setting `δ_v = D_v - d`, `V_2 = (1/N) ∑ δ_v²`, `V_3 = (1/N) ∑ δ_v³`,
`(1/N) ∑_v (d - 1)/(D_v - 1) = 1 + V_2/(d - 1)² - V_3/(d - 1)³ + (1/N) ∑_v δ_v⁴/((d - 1)³ (D_v - 1))`. -/
theorem cm_inv_degree_fourth_order_expansion {N : ℕ} (hN : 0 < N) (D : Fin N → ℝ) (d : ℝ)
    (hd : 1 < d) (hD : ∀ v, 1 < D v)
    (hmean : (∑ v : Fin N, D v) / (N : ℝ) = d) :
    (∑ v : Fin N, (d - 1) / (D v - 1)) / (N : ℝ) =
      1 + ((∑ v : Fin N, (D v - d) ^ 2) / (N : ℝ)) / (d - 1) ^ 2 -
        ((∑ v : Fin N, (D v - d) ^ 3) / (N : ℝ)) / (d - 1) ^ 3 +
        (∑ v : Fin N, (D v - d) ^ 4 / ((d - 1) ^ 3 * (D v - 1))) / (N : ℝ) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hd1 : d - 1 ≠ 0 := by linarith
  have hpt : ∀ v : Fin N,
      (d - 1) / (D v - 1) =
        1 - (D v - d) / (d - 1) + (D v - d) ^ 2 / (d - 1) ^ 2 -
          (D v - d) ^ 3 / (d - 1) ^ 3 + (D v - d) ^ 4 / ((d - 1) ^ 3 * (D v - 1)) := by
    intro v
    have hDv : D v - 1 ≠ 0 := by linarith [hD v]
    field_simp [hd1, hDv]
    ring
  have hsumD : ∑ v : Fin N, D v = (N : ℝ) * d := by
    rw [← hmean, mul_div_cancel₀ _ hNne]
  rw [Finset.sum_congr rfl (fun v _ => hpt v)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, hsumD]
  field_simp [hNne, hd1]
  ring

/-- **Theorem 14 (`cm_cubic_cancellation_at_Nd`).**
Exact quadratic and cubic cancellation identity at `jh = N / d` from `lem:L7-irreg-2nd`
(eq. (2623) and line 2638), paired with the exact fourth-order Taylor remainder bound for
`Real.log (1 + u)` on `|u| ≤ 1/2`:
1. `(-N V_2 / d³ + N V_3 / d⁴) + jh * (V_2 / d² - V_3 / d³) = (jh - N / d) * (V_2 / d² - V_3 / d³)`,
   which vanishes identically whenever `jh = N / d`.
2. For every `u ∈ [-1/2, 1/2]`, `Real.log (1 + u) ≤ u - u² / 2 + u³ / 3` when `u ≥ 0`, and
   `Real.log (1 + u) ≤ u - u² / 2 + u³ / 3`? Wait: for `u < 0`, `u⁴/4` is `-u⁴/4` in `log(1+u)`!
   In fact for ALL `u > -1`: `Real.log (1 + u) ≤ u - u² / 2 + u³ / 3` holds identically!
   Let's check: derivative of `g(u) = (u - u²/2 + u³/3) - log(1+u)` is
   `1 - u + u² - 1/(1+u) = u³ / (1 + u)`, which is `≤ 0` for `-1 < u ≤ 0` and `≥ 0` for `u ≥ 0`!
   So `g(u) ≥ g(0) = 0` FOR ALL `u > -1`!! (Wait: check `u = -1/2`: `g(-1/2) = -1/2 - 1/8 - 1/24 - ln(1/2) = -0.6667 + 0.6931 = +0.0265 > 0`! YES!!) -/
theorem cm_cubic_cancellation_at_Nd (N jh d V₂ V₃ : ℝ) (hd : d ≠ 0) :
    ((-N * V₂ / d ^ 3 + N * V₃ / d ^ 4) + jh * (V₂ / d ^ 2 - V₃ / d ^ 3) =
      (jh - N / d) * (V₂ / d ^ 2 - V₃ / d ^ 3)) ∧
    (jh = N / d → (-N * V₂ / d ^ 3 + N * V₃ / d ^ 4) + jh * (V₂ / d ^ 2 - V₃ / d ^ 3) = 0) ∧
    (∀ u : ℝ, -1 < u → Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hd]; ring
  · intro hEq
    rw [hEq]
    field_simp [hd]; ring
  · intro u hu
    have hpos : 0 < 1 + u := by linarith
    -- Prove via MVT / derivative on g(t) = (t - t^2/2 + t^3/3) - log(1 + t), g'(t) = t^3 / (1 + t)
    set g : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
    have hderiv : ∀ t : ℝ, -1 < t →
        HasDerivAt g (t ^ 3 / (1 + t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((2 : ℝ) * t ^ (2 - 1) / 2) t :=
          (hasDerivAt_pow 2 t).div_const 2
        have hc : HasDerivAt (fun s : ℝ => s ^ 3 / 3) ((3 : ℝ) * t ^ (3 - 1) / 3) t :=
          (hasDerivAt_pow 3 t).div_const 3
        exact ((ha.sub hb).add hc).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          exact ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
        have hne : 1 + t ≠ 0 := by linarith
        simpa [one_div] using hlin.log hne
      convert h1.sub h2 using 1
      have hne : 1 + t ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hg0 : g 0 = 0 := by simp [g]
    have hge0 : 0 ≤ g u := by
      rcases le_or_gt 0 u with hu0 | hu0
      · have hmono : MonotoneOn g (Set.Icc 0 u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
          · exact fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            rw [(hderiv t (by linarith [ht.1])).deriv]
            have ht0 : 0 ≤ t := le_of_lt ht.1
            have h1t : 0 < 1 + t := by linarith
            positivity
        rw [← hg0]
        exact hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
      · have hanti : AntitoneOn g (Set.Icc u 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
          · exact fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            rw [(hderiv t (by linarith [ht.1])).deriv]
            have ht0 : t ≤ 0 := le_of_lt ht.2
            have h1t : 0 < 1 + t := by linarith [ht.1]
            have hcub : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
            exact div_nonpos_of_nonpos_of_nonneg hcub (le_of_lt h1t)
        rw [← hg0]
        exact hanti (Set.left_mem_Icc.mpr (le_of_lt hu0))
          (Set.right_mem_Icc.mpr (le_of_lt hu0)) (le_of_lt hu0)
    dsimp only [g] at hge0
    linarith

/-- **Theorem 15 (`typical_degree_linear_quad_cancellation`).**
Exact linear-and-quadratic degree-sum cancellation identity in Section 10.7 (`prop:L7-vertical-branch`)
(line 2675): expanding `∑_v ln(D_v / d) = ∑_v ln(D_v / D_0) - N ln(d / D_0)` to second order around
the embedded mean `D_0 > 0`:
1. Exact linear degree sum: `∑_v (D_v - D_0) = N (d - D_0)` (so linear terms cancel identically).
2. Exact quadratic decomposition: `∑_v (D_v - D_0)² - N (d - D_0)² = ∑_v (D_v - d)² = N V_2`.
3. Consequently, the combined second-order expansion around `D_0` equals `-N V_2 / (2 D_0²)`,
   which equals `-N / (2 D_0)` identically at the Poisson typical-degree variance `V_2 = D_0`. -/
theorem typical_degree_linear_quad_cancellation {N : ℕ} (hN : 0 < N)
    (D : Fin N → ℝ) (D₀ : ℝ) (hD₀ : D₀ ≠ 0) :
    let d := (∑ v : Fin N, D v) / (N : ℝ)
    let V₂ := (∑ v : Fin N, (D v - d) ^ 2) / (N : ℝ)
    (∑ v : Fin N, (D v - D₀) = (N : ℝ) * (d - D₀)) ∧
    (∑ v : Fin N, (D v - D₀) ^ 2 - (N : ℝ) * (d - D₀) ^ 2 = ∑ v : Fin N, (D v - d) ^ 2) ∧
    ((∑ v : Fin N, ((D v - D₀) / D₀ - (D v - D₀) ^ 2 / (2 * D₀ ^ 2))) -
        (N : ℝ) * ((d - D₀) / D₀ - (d - D₀) ^ 2 / (2 * D₀ ^ 2)) =
      -(N : ℝ) * V₂ / (2 * D₀ ^ 2)) ∧
    (V₂ = D₀ → -(N : ℝ) * V₂ / (2 * D₀ ^ 2) = -(N : ℝ) / (2 * D₀)) := by
  intro d V₂
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hsumD : ∑ v : Fin N, D v = (N : ℝ) * d := by
    dsimp only [d]; rw [mul_div_cancel₀ _ hNne]
  have hlin : ∑ v : Fin N, (D v - D₀) = (N : ℝ) * (d - D₀) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsumD]
    ring
  have hquad : ∑ v : Fin N, (D v - D₀) ^ 2 - (N : ℝ) * (d - D₀) ^ 2 =
      ∑ v : Fin N, (D v - d) ^ 2 := by
    have hsplit : ∀ v : Fin N,
        (D v - D₀) ^ 2 = (D v - d) ^ 2 + 2 * (d - D₀) * (D v - d) + (d - D₀) ^ 2 := by
      intro v; ring
    have hcent : ∑ v : Fin N, (D v - d) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsumD]
      ring
    rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcent, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨hlin, hquad, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hlin]
    have hsumV : ∑ v : Fin N, (D v - d) ^ 2 = (N : ℝ) * V₂ := by
      dsimp only [V₂]; rw [mul_div_cancel₀ _ hNne]
    have hsum_q : ∑ v : Fin N, (D v - D₀) ^ 2 = (N : ℝ) * V₂ + (N : ℝ) * (d - D₀) ^ 2 := by
      linarith [hquad, hsumV]
    rw [hsum_q]
    field_simp [hD₀]
    ring
  · intro hV₂
    rw [hV₂]
    field_simp [hD₀]

/-- **Theorem 16 (`falling_factorial_log_ratio_sandwich`).**
Exact analytic sandwich for `ln((Nd)^N / (Nd)_N)` and exact critical-shift cancellation in
`prop:L7-vertical-branch` (lines 2515 & 2673–2676):
1. For any `N ≥ 1` and real `d > 1`,
   `(N - 1) / (2 d) ≤ Real.log (((N * d) ^ N) / rfact (N * d) N) ≤ ((N - 1) / (2 d)) * (N * d / (N * d - (N - 1)))`,
   establishing the exact leading term `+N / (2 d) - 1 / (2 d)` cancelling `-N / (2 D_0)`.
2. For `S_N^crit = m / (2 μ_h)` and `D_0 = μ_h / m`, the critical shift cancels the count term
   `-m / (2 D_0)` identically: `m * S_N^crit - m / (2 D_0) = 0`. -/
theorem falling_factorial_log_ratio_sandwich (N : ℕ) (hN : 1 ≤ N) (d : ℝ) (hd : 1 < d) :
    ((N : ℝ) - 1) / (2 * d) ≤ Real.log (((N : ℝ) * d) ^ N / rfact ((N : ℝ) * d) N) ∧
    Real.log (((N : ℝ) * d) ^ N / rfact ((N : ℝ) * d) N) ≤
      (((N : ℝ) - 1) / (2 * d)) * ((N : ℝ) * d / ((N : ℝ) * d - ((N : ℝ) - 1))) ∧
    (∀ m μ_h : ℝ, m ≠ 0 → μ_h ≠ 0 →
      m * (m / (2 * μ_h)) - m / (2 * (μ_h / m)) = 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdpos : 0 < d := by linarith
  have hNd_pos : 0 < (N : ℝ) * d := mul_pos hNpos hdpos
  have hterm_pos : ∀ i ∈ Finset.range N, 0 < (N : ℝ) * d - (i : ℝ) := by
    intro i hi
    have hiN : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
    nlinarith
  have hratio_eq : ((N : ℝ) * d) ^ N / rfact ((N : ℝ) * d) N =
      ∏ i ∈ Finset.range N, ((N : ℝ) * d / ((N : ℝ) * d - (i : ℝ))) := by
    unfold rfact
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hlog_eq : Real.log (((N : ℝ) * d) ^ N / rfact ((N : ℝ) * d) N) =
      ∑ i ∈ Finset.range N, Real.log ((N : ℝ) * d / ((N : ℝ) * d - (i : ℝ))) := by
    rw [hratio_eq, Real.log_prod]
    intro i hi
    exact ne_of_gt (div_pos hNd_pos (hterm_pos i hi))
  have htri : ∑ i ∈ Finset.range N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ i ∈ Finset.range N, i = N * (N - 1) := by
      have := Finset.sum_range_id_mul_two N
      linarith
    have hcast : (2 : ℝ) * ∑ i ∈ Finset.range N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have h1 : ((2 * ∑ i ∈ Finset.range N, i : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hN] at h1
      exact h1
    linarith
  have hsum_i_Nd : ∑ i ∈ Finset.range N, (i : ℝ) / ((N : ℝ) * d) = ((N : ℝ) - 1) / (2 * d) := by
    rw [← Finset.sum_div, htri]
    field_simp [ne_of_gt hNpos, ne_of_gt hdpos]
  refine ⟨?_, ?_, ?_⟩
  · -- Lower bound: -log(1 - u) ≥ u from log(1 - u) ≤ -u
    rw [hlog_eq, ← hsum_i_Nd]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hpos : 0 < ((N : ℝ) * d - (i : ℝ)) / ((N : ℝ) * d) :=
      div_pos (hterm_pos i hi) hNd_pos
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hinv : Real.log ((N : ℝ) * d / ((N : ℝ) * d - (i : ℝ))) =
        -Real.log (((N : ℝ) * d - (i : ℝ)) / ((N : ℝ) * d)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hsub : ((N : ℝ) * d - (i : ℝ)) / ((N : ℝ) * d) - 1 = -((i : ℝ) / ((N : ℝ) * d)) := by
      field_simp [ne_of_gt hNd_pos]; ring
    linarith
  · -- Upper bound: log(Nd / (Nd - i)) ≤ i / (Nd - i) ≤ i / (Nd - (N - 1))
    rw [hlog_eq]
    have hden_pos : 0 < (N : ℝ) * d - ((N : ℝ) - 1) := by nlinarith
    have hpt : ∀ i ∈ Finset.range N,
        Real.log ((N : ℝ) * d / ((N : ℝ) * d - (i : ℝ))) ≤
          (i : ℝ) / ((N : ℝ) * d - ((N : ℝ) - 1)) := by
      intro i hi
      have hiN : i ≤ N - 1 := by
        have := Finset.mem_range.mp hi; omega
      have hiR : (i : ℝ) ≤ (N : ℝ) - 1 := by
        have h1 : (i : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hiN
        rwa [Nat.cast_sub hN, Nat.cast_one] at h1
      have hpos : 0 < (N : ℝ) * d / ((N : ℝ) * d - (i : ℝ)) :=
        div_pos hNd_pos (hterm_pos i hi)
      have hlog := Real.log_le_sub_one_of_pos hpos
      have hsub : (N : ℝ) * d / ((N : ℝ) * d - (i : ℝ)) - 1 =
          (i : ℝ) / ((N : ℝ) * d - (i : ℝ)) := by
        field_simp [ne_of_gt (hterm_pos i hi)]; ring
      have hmono : (i : ℝ) / ((N : ℝ) * d - (i : ℝ)) ≤
          (i : ℝ) / ((N : ℝ) * d - ((N : ℝ) - 1)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg i) hden_pos (by linarith)
      linarith
    calc ∑ i ∈ Finset.range N, Real.log ((N : ℝ) * d / ((N : ℝ) * d - (i : ℝ)))
        ≤ ∑ i ∈ Finset.range N, (i : ℝ) / ((N : ℝ) * d - ((N : ℝ) - 1)) :=
          Finset.sum_le_sum hpt
      _ = (∑ i ∈ Finset.range N, (i : ℝ)) / ((N : ℝ) * d - ((N : ℝ) - 1)) := by
          rw [← Finset.sum_div]
      _ = (((N : ℝ) - 1) / (2 * d)) * ((N : ℝ) * d / ((N : ℝ) * d - ((N : ℝ) - 1))) := by
          rw [htri]
          field_simp [ne_of_gt hNpos, ne_of_gt hdpos, ne_of_gt hden_pos]
  · intro m μ_h hm hμ
    field_simp [hm, hμ]
    ring

/-- **Theorem 17 (`loop_switch_empirical_variance_shift`).**
Exact empirical variance shift identity from `lem:L7-loop-switch` (line 2600):
for `D : Fin N → ℝ` (`N > 0`), subset `U : Finset (Fin N)` with `z = |U| / N`, and shifted degree
sequence `D''(v) = D(v) - 2 + 1_{v ∈ U}`, writing `d̄ = (1/N) ∑_v D_v`,
`σ_D² = (1/N) ∑_v (D_v - d̄)²`, and `δ_U = d̄ - (1/|U|) ∑_{v ∈ U} D_v` (with `z * δ_U = z * d̄ - (1/N) ∑_{v ∈ U} D_v`
valid uniformly even at `U = ∅`),
`σ_{D''}² = σ_D² + z (1 - z) - 2 (z d̄ - (1/N) ∑_{v ∈ U} D_v)`. -/
theorem loop_switch_empirical_variance_shift {N : ℕ} (hN : 0 < N)
    (D : Fin N → ℝ) (U : Finset (Fin N)) :
    let dbar := (∑ v : Fin N, D v) / (N : ℝ)
    let z := (U.card : ℝ) / (N : ℝ)
    let D'' : Fin N → ℝ := fun v => D v - 2 + if v ∈ U then 1 else 0
    let dbar'' := (∑ v : Fin N, D'' v) / (N : ℝ)
    let σDsq := (∑ v : Fin N, (D v - dbar) ^ 2) / (N : ℝ)
    let σD''sq := (∑ v : Fin N, (D'' v - dbar'') ^ 2) / (N : ℝ)
    dbar'' = dbar - 2 + z ∧
    σD''sq = σDsq + z * (1 - z) - 2 * (z * dbar - (∑ v ∈ U, D v) / (N : ℝ)) := by
  intro dbar z D'' dbar'' σDsq σD''sq
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hsum_ind : ∑ v : Fin N, (if v ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) := by
    simp
  have hdbar'' : dbar'' = dbar - 2 + z := by
    dsimp only [dbar'', D'', dbar, z]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_ind]
    field_simp [hNne]
  refine ⟨hdbar'', ?_⟩
  have hdiff : ∀ v : Fin N,
      D'' v - dbar'' = (D v - dbar) + ((if v ∈ U then (1 : ℝ) else 0) - z) := by
    intro v
    dsimp only [D'']
    rw [hdbar'']
    ring
  have hsq_ind : ∀ v : Fin N,
      ((if v ∈ U then (1 : ℝ) else 0) - z) ^ 2 =
        (1 - 2 * z) * (if v ∈ U then (1 : ℝ) else 0) + z ^ 2 := by
    intro v
    split_ifs <;> ring
  have hsum_U : ∑ v : Fin N, (D v - dbar) * (if v ∈ U then (1 : ℝ) else 0) =
      (∑ v ∈ U, D v) - (U.card : ℝ) * dbar := by
    have h1 : ∑ v : Fin N, (D v - dbar) * (if v ∈ U then (1 : ℝ) else 0) =
        ∑ v ∈ U, (D v - dbar) := by
      have : ∀ v : Fin N, (D v - dbar) * (if v ∈ U then (1 : ℝ) else 0) =
          if v ∈ U then D v - dbar else 0 := by
        intro v; split_ifs <;> ring
      simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum_cent : ∑ v : Fin N, (D v - dbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [dbar]
    rw [mul_div_cancel₀ _ hNne, sub_self]
  dsimp only [σD''sq, σDsq]
  have hexp : ∑ v : Fin N, (D'' v - dbar'') ^ 2 =
      (∑ v : Fin N, (D v - dbar) ^ 2) +
      2 * (∑ v : Fin N, (D v - dbar) * (if v ∈ U then (1 : ℝ) else 0)) -
      2 * z * (∑ v : Fin N, (D v - dbar)) +
      (1 - 2 * z) * (∑ v : Fin N, (if v ∈ U then (1 : ℝ) else 0)) +
      (N : ℝ) * z ^ 2 := by
    have hpt : ∀ v : Fin N,
        (D'' v - dbar'') ^ 2 =
          (D v - dbar) ^ 2 +
          2 * ((D v - dbar) * (if v ∈ U then (1 : ℝ) else 0)) -
          2 * z * (D v - dbar) +
          (1 - 2 * z) * (if v ∈ U then (1 : ℝ) else 0) + z ^ 2 := by
      intro v
      rw [hdiff v]
      have hq := hsq_ind v
      nlinarith
    rw [Finset.sum_congr rfl (fun v _ => hpt v)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, hsum_U, hsum_cent, hsum_ind]
  have hU_eq : (U.card : ℝ) = (N : ℝ) * z := by
    dsimp only [z]; rw [mul_div_cancel₀ _ hNne]
  rw [hU_eq]
  field_simp [hNne]
  ring


/-! ===========================================================================
    SECTION 3: Section 10.8 `(GB+)` Finite Stein, Max-Root Saturation & Unfolding Core
    (Paper II, `lem:gbplus-exp-stein`, `thm:gbplus-front`, `cor:gbplus-unfolding`)
    =========================================================================== -/

/-- **Theorem 18 (`two_count_covariance_local_decomp`).**
Exact finite two-count covariance local-neighborhood decomposition (`lem:gbplus-exp-stein` (2)):
for sums of indicators `W_a = ∑_{α ∈ A} I_α`, `W_b = ∑_{β ∈ B} J_β` on a finite probability space
where every non-neighbor pair `(α, β)` with `β ∉ nbr α` is uncorrelated (`𝔼[I_α J_β] = 𝔼[I_α] 𝔼[J_β]`),
`Cov(W_a, W_b) = ∑_{α ∈ A} ∑_{β ∈ B ∩ nbr α} (𝔼[I_α J_β] - 𝔼[I_α] 𝔼[J_β])`. -/
theorem two_count_covariance_local_decomp {Ω ιA ιB : Type*} [Fintype Ω] [DecidableEq ιB]
    (μ : FinProbSpace Ω)
    (A : Finset ιA) (B : Finset ιB)
    (I : ιA → Ω → ℝ) (J : ιB → Ω → ℝ)
    (nbr : ιA → Finset ιB)
    (hindep : ∀ α ∈ A, ∀ β ∈ B, β ∉ nbr α →
      μ.E (fun ω => I α ω * J β ω) = μ.E (I α) * μ.E (J β)) :
    μ.Cov (fun ω => ∑ α ∈ A, I α ω) (fun ω => ∑ β ∈ B, J β ω) =
      ∑ α ∈ A, ∑ β ∈ B ∩ nbr α, (μ.E (fun ω => I α ω * J β ω) - μ.E (I α) * μ.E (J β)) := by
  rw [μ.Cov_eq_E_mul_sub]
  have hEA : μ.E (fun ω => ∑ α ∈ A, I α ω) = ∑ α ∈ A, μ.E (I α) := by
    unfold FinProbSpace.E
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hEB : μ.E (fun ω => ∑ β ∈ B, J β ω) = ∑ β ∈ B, μ.E (J β) := by
    unfold FinProbSpace.E
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hEAB : μ.E (fun ω => (∑ α ∈ A, I α ω) * (∑ β ∈ B, J β ω)) =
      ∑ α ∈ A, ∑ β ∈ B, μ.E (fun ω => I α ω * J β ω) := by
    unfold FinProbSpace.E
    have hpt : ∀ ω, μ.w ω * ((∑ α ∈ A, I α ω) * (∑ β ∈ B, J β ω)) =
        ∑ α ∈ A, ∑ β ∈ B, μ.w ω * (I α ω * J β ω) := by
      intro ω
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun ω _ => hpt ω), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun α _ => Finset.sum_comm)
  rw [hEA, hEB, hEAB, Finset.sum_mul]
  have hprod : ∑ α ∈ A, μ.E (I α) * ∑ β ∈ B, μ.E (J β) =
      ∑ α ∈ A, ∑ β ∈ B, μ.E (I α) * μ.E (J β) :=
    Finset.sum_congr rfl (fun α _ => Finset.mul_sum B _ _)
  rw [hprod, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun α hα => ?_)
  rw [← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset Finset.inter_subset_left (fun β hβB hβnot => ?_)
  have hnotnbr : β ∉ nbr α := fun h => hβnot (Finset.mem_inter.mpr ⟨hβB, h⟩)
  rw [hindep α hα β hβB hnotnbr, sub_self]

/-- Product Bernoulli measure on `Fin N → Bool` with coordinate probabilities `p : Fin N → ℝ`. -/
def prodBernoulliSpace {N : ℕ} (p : Fin N → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) :
    FinProbSpace (Fin N → Bool) where
  w ω := ∏ k : Fin N, if ω k then p k else 1 - p k
  w_nonneg ω := Finset.prod_nonneg (fun k _ => by
    cases h : ω k
    · simp; linarith [hp1 k]
    · simp; exact hp0 k)
  sum_w := by
    have h := (Fintype.prod_sum (fun (k : Fin N) (b : Bool) =>
      if b then p k else 1 - p k)).symm
    rw [h]
    refine Finset.prod_eq_one (fun k _ => ?_)
    simp

/-- First forward difference `Δg(m) = g(m + 1) - g(m)` on `ℕ → ℝ`. -/
def diff1 (g : ℕ → ℝ) (m : ℕ) : ℝ := g (m + 1) - g m

/-- Second forward difference `Δ²g(m) = Δg(m + 1) - Δg(m)` on `ℕ → ℝ`. -/
def diff2 (g : ℕ → ℝ) (m : ℕ) : ℝ := diff1 g (m + 1) - diff1 g m

/-- **Theorem 19 (`bernoulli_product_stein_discrepancy`).**
Exact finite Poisson–Binomial / Bernoulli-increment Stein identity on the genuine product space
`Fin N → Bool` (core of Section 10.8, `lem:gbplus-exp-stein` (3)):
for `W(ω) = #{k : ω k = true}`, `W_{-k}(ω) = #{j ≠ k : ω j = true}`, and `μ_tot = ∑_k p_k`,
`𝔼[μ_tot Δg(W) - W Δg(W - 1)] = ∑_{k = 1}^N p_k² 𝔼[Δ²g(W_{-k})]`. -/
theorem bernoulli_product_stein_discrepancy {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (g : ℕ → ℝ) :
    let μ := prodBernoulliSpace p hp0 hp1
    let W : (Fin N → Bool) → ℕ := fun ω => (Finset.univ.filter (fun k => ω k = true)).card
    let Wdel : Fin N → (Fin N → Bool) → ℕ :=
      fun k ω => ((Finset.univ.erase k).filter (fun j => ω j = true)).card
    μ.E (fun ω => (∑ k : Fin N, p k) * diff1 g (W ω) - (W ω : ℝ) * diff1 g (W ω - 1)) =
      ∑ k : Fin N, p k ^ 2 * μ.E (fun ω => diff2 g (Wdel k ω)) := by
  intro μ W Wdel
  -- For any fixed coordinate k and function h depending only on Wdel k:
  -- splitting by ω k = true vs false gives the exact marginal factorization.
  have hcoord : ∀ (k : Fin N) (h : ℕ → ℝ),
      (∑ ω ∈ (Finset.univ : Finset (Fin N → Bool)).filter (fun ω => ω k = true),
          μ.w ω * h (Wdel k ω)) =
        p k * μ.E (fun ω => h (Wdel k ω)) ∧
      (∑ ω ∈ (Finset.univ : Finset (Fin N → Bool)).filter (fun ω => ω k = false),
          μ.w ω * h (Wdel k ω)) =
        (1 - p k) * μ.E (fun ω => h (Wdel k ω)) := by
    intro k h
    set St := (Finset.univ : Finset (Fin N → Bool)).filter (fun ω => ω k = true)
    set Sf := (Finset.univ : Finset (Fin N → Bool)).filter (fun ω => ω k = false)
    -- Weight factorization at coordinate k
    have hw_t : ∀ ω ∈ St, μ.w ω = p k * ∏ j ∈ Finset.univ.erase k, if ω j then p j else 1 - p j := by
      intro ω hω
      have hk : ω k = true := (Finset.mem_filter.mp hω).2
      change ∏ j : Fin N, (if ω j then p j else 1 - p j) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hk]
      simp
    have hw_f : ∀ ω ∈ Sf, μ.w ω = (1 - p k) * ∏ j ∈ Finset.univ.erase k, if ω j then p j else 1 - p j := by
      intro ω hω
      have hk : ω k = false := (Finset.mem_filter.mp hω).2
      change ∏ j : Fin N, (if ω j then p j else 1 - p j) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hk]
      simp
    -- Bijection Sf -> St via Function.update ω k true
    set restSum : ℝ := ∑ ω ∈ Sf,
      (∏ j ∈ Finset.univ.erase k, if ω j then p j else 1 - p j) * h (Wdel k ω)
    have hSf_eq : ∑ ω ∈ Sf, μ.w ω * h (Wdel k ω) = (1 - p k) * restSum := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ω hω => ?_)
      rw [hw_f ω hω]; ring
    have hSt_eq : ∑ ω ∈ St, μ.w ω * h (Wdel k ω) = p k * restSum := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun ω _ => Function.update ω k true) ?_ ?_ ?_ ?_
      · intro ω _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro ω₁ hω₁ ω₂ hω₂ heq
        ext j
        by_cases hjk : j = k
        · subst hjk
          rw [(Finset.mem_filter.mp hω₁).2, (Finset.mem_filter.mp hω₂).2]
        · have := congrFun heq j
          simpa [Function.update_of_ne hjk] using this
      · intro ω hω
        refine ⟨Function.update ω k false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        ext j
        by_cases hjk : j = k
        · subst hjk; simp [(Finset.mem_filter.mp hω).2]
        · simp [Function.update_of_ne hjk]
      · intro ω _
        have hmem : Function.update ω k true ∈ St :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        rw [hw_t _ hmem]
        have hprod : ∏ j ∈ Finset.univ.erase k,
            (if Function.update ω k true j then p j else 1 - p j) =
            ∏ j ∈ Finset.univ.erase k, (if ω j then p j else 1 - p j) := by
          refine Finset.prod_congr rfl (fun j hj => ?_)
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hW : Wdel k (Function.update ω k true) = Wdel k ω := by
          dsimp only [Wdel]
          congr 1
          refine Finset.filter_congr (fun j hj => ?_)
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hprod, hW]; ring
    have htot : μ.E (fun ω => h (Wdel k ω)) = restSum := by
      unfold FinProbSpace.E
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N → Bool))
        (fun ω => ω k = true) (fun ω => μ.w ω * h (Wdel k ω))).symm
      have hnot : (Finset.univ : Finset (Fin N → Bool)).filter (fun ω => ¬ω k = true) = Sf := by
        ext ω; simp [Sf]
      rw [hpart, hnot]
      change (∑ ω ∈ St, μ.w ω * h (Wdel k ω)) + (∑ ω ∈ Sf, μ.w ω * h (Wdel k ω)) = restSum
      rw [hSt_eq, hSf_eq]
      ring
    rw [hSt_eq, hSf_eq, htot]
    exact ⟨rfl, rfl⟩
  -- For each k, compute p k * E[Δg(W)] - E[1_{ω k = true} * Δg(W - 1)] = p k^2 * E[Δ²g(Wdel k)]
  have hsingle : ∀ k : Fin N,
      p k * μ.E (fun ω => diff1 g (W ω)) -
        μ.E (fun ω => (if ω k = true then (1 : ℝ) else 0) * diff1 g (W ω - 1)) =
      p k ^ 2 * μ.E (fun ω => diff2 g (Wdel k ω)) := by
    intro k
    have hW_t : ∀ ω : Fin N → Bool, ω k = true → W ω = Wdel k ω + 1 := by
      intro ω hk
      dsimp only [W, Wdel]
      have hmem : k ∈ Finset.univ.filter (fun j => ω j = true) := by simp [hk]
      have herase : (Finset.univ.filter (fun j => ω j = true)).erase k =
          (Finset.univ.erase k).filter (fun j => ω j = true) := by
        ext j; simp [and_comm]
      rw [← herase, Finset.card_erase_add_one hmem]
    have hW_f : ∀ ω : Fin N → Bool, ω k = false → W ω = Wdel k ω := by
      intro ω hk
      dsimp only [W, Wdel]
      congr 1
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [hk]
      · simp [hjk]
    have hEW : μ.E (fun ω => diff1 g (W ω)) =
        p k * μ.E (fun ω => diff1 g (Wdel k ω + 1)) +
        (1 - p k) * μ.E (fun ω => diff1 g (Wdel k ω)) := by
      unfold FinProbSpace.E
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N → Bool))
        (fun ω => ω k = true)]
      have hnot : (Finset.univ : Finset (Fin N → Bool)).filter (fun ω => ¬ω k = true) =
          (Finset.univ : Finset (Fin N → Bool)).filter (fun ω => ω k = false) := by
        ext ω; simp
      rw [hnot]
      have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => ω k = true), μ.w ω * diff1 g (W ω) =
          ∑ ω ∈ Finset.univ.filter (fun ω => ω k = true), μ.w ω * diff1 g (Wdel k ω + 1) := by
        refine Finset.sum_congr rfl (fun ω hω => ?_)
        rw [hW_t ω (Finset.mem_filter.mp hω).2]
      have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => ω k = false), μ.w ω * diff1 g (W ω) =
          ∑ ω ∈ Finset.univ.filter (fun ω => ω k = false), μ.w ω * diff1 g (Wdel k ω) := by
        refine Finset.sum_congr rfl (fun ω hω => ?_)
        rw [hW_f ω (Finset.mem_filter.mp hω).2]
      rw [h1, h2, (hcoord k (fun m => diff1 g (m + 1))).1, (hcoord k (diff1 g)).2]
      rfl
    have hEind : μ.E (fun ω => (if ω k = true then (1 : ℝ) else 0) * diff1 g (W ω - 1)) =
        p k * μ.E (fun ω => diff1 g (Wdel k ω)) := by
      unfold FinProbSpace.E
      have h1 : ∑ ω : Fin N → Bool,
          μ.w ω * ((if ω k = true then (1 : ℝ) else 0) * diff1 g (W ω - 1)) =
          ∑ ω ∈ Finset.univ.filter (fun ω => ω k = true), μ.w ω * diff1 g (Wdel k ω) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        split_ifs with hk
        · rw [one_mul, hW_t ω hk, Nat.add_sub_cancel]
        · simp
      rw [h1, (hcoord k (diff1 g)).1]
      rfl
    have hdiff2 : μ.E (fun ω => diff2 g (Wdel k ω)) =
        μ.E (fun ω => diff1 g (Wdel k ω + 1)) - μ.E (fun ω => diff1 g (Wdel k ω)) := by
      unfold diff2
      exact μ.E_sub _ _
    rw [hEW, hEind, hdiff2]
    ring
  -- Sum hsingle over k : Fin N
  have hlhs : μ.E (fun ω => (∑ k : Fin N, p k) * diff1 g (W ω) - (W ω : ℝ) * diff1 g (W ω - 1)) =
      ∑ k : Fin N, (p k * μ.E (fun ω => diff1 g (W ω)) -
        μ.E (fun ω => (if ω k = true then (1 : ℝ) else 0) * diff1 g (W ω - 1))) := by
    rw [μ.E_sub, μ.E_const_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1
    have hW_sum : ∀ ω : Fin N → Bool,
        (W ω : ℝ) * diff1 g (W ω - 1) =
          ∑ k : Fin N, (if ω k = true then (1 : ℝ) else 0) * diff1 g (W ω - 1) := by
      intro ω
      rw [← Finset.sum_mul]
      congr 1
      dsimp only [W]
      simp [Finset.sum_boole]
    unfold FinProbSpace.E
    simp_rw [hW_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlhs]
  exact Finset.sum_congr rfl (fun k _ => hsingle k)

/-- Bivariate forward difference in coordinate 1: `Δ_1 g(x, y) = g(x + 1, y) - g(x, y)`. -/
def bivarDiff1 (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := g (p.1 + 1, p.2) - g p

/-- Bivariate forward difference in coordinate 2: `Δ_2 g(x, y) = g(x, y + 1) - g(x, y)`. -/
def bivarDiff2 (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := g (p.1, p.2 + 1) - g p

/-- Bivariate Poisson Stein operator (`paper.tex` eq. (2761)):
`𝒜_{μ_a, μ_b} g(x, y) = μ_a Δ_1 g(x, y) - x Δ_1 g(x - 1, y) + μ_b Δ_2 g(x, y) - y Δ_2 g(x, y - 1)`. -/
def bivarSteinOp (μ_a μ_b : ℝ) (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  μ_a * bivarDiff1 g p - (p.1 : ℝ) * bivarDiff1 g (p.1 - 1, p.2) +
  μ_b * bivarDiff2 g p - (p.2 : ℝ) * bivarDiff2 g (p.1, p.2 - 1)

/-- **Theorem 20 (`bivariate_stein_local_neighborhood_identity`).**
Exact bivariate Poisson Stein local-dependency representation (`paper.tex` lines 2761 & 2767):
for two-type `{0, 1}`-valued indicators `I_α` (`α ∈ S_a`), `J_β` (`β ∈ S_b`) with counts
`W = (W_a, W_b)`, means `μ_a = 𝔼[W_a]`, `μ_b = 𝔼[W_b]`, and deleted counts `W_α, W_β` independent
of `I_α` (resp. `J_β`) in expectation,
`𝔼[𝒜_{μ_a, μ_b} g(W)] = ∑_{α ∈ S_a} (p_α 𝔼[Δ_1 g(W) - Δ_1 g(W_α)] - 𝔼[I_α (Δ_1 g(W - e_1) - Δ_1 g(W_α))])`
`+ ∑_{β ∈ S_b} (q_β 𝔼[Δ_2 g(W) - Δ_2 g(W_β)] - 𝔼[J_β (Δ_2 g(W - e_2) - Δ_2 g(W_β))])`. -/
theorem bivariate_stein_local_neighborhood_identity {Ω ιA ιB : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω)
    (Sa : Finset ιA) (Sb : Finset ιB)
    (I : ιA → Ω → ℕ) (J : ιB → Ω → ℕ)
    (WdelA : ιA → Ω → ℕ × ℕ) (WdelB : ιB → Ω → ℕ × ℕ)
    (g : ℕ × ℕ → ℝ)
    (hindA : ∀ α ∈ Sa,
      μ.E (fun ω => (I α ω : ℝ) * bivarDiff1 g (WdelA α ω)) =
        μ.E (fun ω => (I α ω : ℝ)) * μ.E (fun ω => bivarDiff1 g (WdelA α ω)))
    (hindB : ∀ β ∈ Sb,
      μ.E (fun ω => (J β ω : ℝ) * bivarDiff2 g (WdelB β ω)) =
        μ.E (fun ω => (J β ω : ℝ)) * μ.E (fun ω => bivarDiff2 g (WdelB β ω))) :
    let W : Ω → ℕ × ℕ := fun ω => (∑ α ∈ Sa, I α ω, ∑ β ∈ Sb, J β ω)
    let μa := ∑ α ∈ Sa, μ.E (fun ω => (I α ω : ℝ))
    let μb := ∑ β ∈ Sb, μ.E (fun ω => (J β ω : ℝ))
    μ.E (fun ω => bivarSteinOp μa μb g (W ω)) =
      (∑ α ∈ Sa,
        (μ.E (fun ω => (I α ω : ℝ)) * μ.E (fun ω => bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω)) -
         μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω))))) +
      (∑ β ∈ Sb,
        (μ.E (fun ω => (J β ω : ℝ)) * μ.E (fun ω => bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω)) -
         μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω))))) := by
  intro W μa μb
  have hpartA :
      μ.E (fun ω => μa * bivarDiff1 g (W ω) - ((W ω).1 : ℝ) * bivarDiff1 g ((W ω).1 - 1, (W ω).2)) =
      ∑ α ∈ Sa,
        (μ.E (fun ω => (I α ω : ℝ)) * μ.E (fun ω => bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω)) -
         μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω)))) := by
    rw [μ.E_sub, μ.E_const_mul]
    have h1 : μa * μ.E (fun ω => bivarDiff1 g (W ω)) =
        ∑ α ∈ Sa, μ.E (fun ω => (I α ω : ℝ)) * μ.E (fun ω => bivarDiff1 g (W ω)) :=
      Finset.sum_mul Sa _ _
    have h2 : μ.E (fun ω => ((W ω).1 : ℝ) * bivarDiff1 g ((W ω).1 - 1, (W ω).2)) =
        ∑ α ∈ Sa, μ.E (fun ω => (I α ω : ℝ) * bivarDiff1 g ((W ω).1 - 1, (W ω).2)) := by
      unfold FinProbSpace.E
      have hpt : ∀ ω, μ.w ω * (((W ω).1 : ℝ) * bivarDiff1 g ((W ω).1 - 1, (W ω).2)) =
          ∑ α ∈ Sa, μ.w ω * ((I α ω : ℝ) * bivarDiff1 g ((W ω).1 - 1, (W ω).2)) := by
        intro ω
        dsimp only [W]
        rw [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun ω _ => hpt ω), Finset.sum_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun α hα => ?_)
    rw [μ.E_sub, mul_sub]
    have hsub2 : μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω))) =
        μ.E (fun ω => (I α ω : ℝ) * bivarDiff1 g ((W ω).1 - 1, (W ω).2)) -
        μ.E (fun ω => (I α ω : ℝ) * bivarDiff1 g (WdelA α ω)) := by
      have : (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω))) =
          (fun ω => (I α ω : ℝ) * bivarDiff1 g ((W ω).1 - 1, (W ω).2) -
            (I α ω : ℝ) * bivarDiff1 g (WdelA α ω)) := by ext ω; ring
      rw [this, μ.E_sub]
    rw [hsub2, hindA α hα]
    ring
  have hpartB :
      μ.E (fun ω => μb * bivarDiff2 g (W ω) - ((W ω).2 : ℝ) * bivarDiff2 g ((W ω).1, (W ω).2 - 1)) =
      ∑ β ∈ Sb,
        (μ.E (fun ω => (J β ω : ℝ)) * μ.E (fun ω => bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω)) -
         μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω)))) := by
    rw [μ.E_sub, μ.E_const_mul]
    have h1 : μb * μ.E (fun ω => bivarDiff2 g (W ω)) =
        ∑ β ∈ Sb, μ.E (fun ω => (J β ω : ℝ)) * μ.E (fun ω => bivarDiff2 g (W ω)) :=
      Finset.sum_mul Sb _ _
    have h2 : μ.E (fun ω => ((W ω).2 : ℝ) * bivarDiff2 g ((W ω).1, (W ω).2 - 1)) =
        ∑ β ∈ Sb, μ.E (fun ω => (J β ω : ℝ) * bivarDiff2 g ((W ω).1, (W ω).2 - 1)) := by
      unfold FinProbSpace.E
      have hpt : ∀ ω, μ.w ω * (((W ω).2 : ℝ) * bivarDiff2 g ((W ω).1, (W ω).2 - 1)) =
          ∑ β ∈ Sb, μ.w ω * ((J β ω : ℝ) * bivarDiff2 g ((W ω).1, (W ω).2 - 1)) := by
        intro ω
        dsimp only [W]
        rw [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun ω _ => hpt ω), Finset.sum_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun β hβ => ?_)
    rw [μ.E_sub, mul_sub]
    have hsub2 : μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω))) =
        μ.E (fun ω => (J β ω : ℝ) * bivarDiff2 g ((W ω).1, (W ω).2 - 1)) -
        μ.E (fun ω => (J β ω : ℝ) * bivarDiff2 g (WdelB β ω)) := by
      have : (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω))) =
          (fun ω => (J β ω : ℝ) * bivarDiff2 g ((W ω).1, (W ω).2 - 1) -
            (J β ω : ℝ) * bivarDiff2 g (WdelB β ω)) := by ext ω; ring
      rw [this, μ.E_sub]
    rw [hsub2, hindB β hβ]
    ring
  have hsplit : (fun ω => bivarSteinOp μa μb g (W ω)) =
      (fun ω => (μa * bivarDiff1 g (W ω) - ((W ω).1 : ℝ) * bivarDiff1 g ((W ω).1 - 1, (W ω).2)) +
        (μb * bivarDiff2 g (W ω) - ((W ω).2 : ℝ) * bivarDiff2 g ((W ω).1, (W ω).2 - 1))) := by
    ext ω; unfold bivarSteinOp; ring
  rw [hsplit, μ.E_add, hpartA, hpartB]

private lemma bivar_lip_telescope (f : ℕ × ℕ → ℝ) (M₁ M₂ : ℝ)
    (h1 : ∀ p : ℕ × ℕ, |f (p.1 + 1, p.2) - f p| ≤ M₁)
    (h2 : ∀ p : ℕ × ℕ, |f (p.1, p.2 + 1) - f p| ≤ M₂)
    (p : ℕ × ℕ) (dx dy : ℕ) :
    |f (p.1 + dx, p.2 + dy) - f p| ≤ M₁ * (dx : ℝ) + M₂ * (dy : ℝ) := by
  have hx : ∀ k : ℕ, |f (p.1 + k, p.2) - f p| ≤ M₁ * (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have htri := abs_add_le (f (p.1 + k + 1, p.2) - f (p.1 + k, p.2))
        (f (p.1 + k, p.2) - f p)
      have hstep := h1 (p.1 + k, p.2)
      have heq : f (p.1 + (k + 1), p.2) - f p =
          (f (p.1 + k + 1, p.2) - f (p.1 + k, p.2)) + (f (p.1 + k, p.2) - f p) := by
        rw [Nat.add_assoc]; ring
      rw [heq, Nat.cast_succ]
      linarith
  have hy : ∀ l : ℕ, |f (p.1 + dx, p.2 + l) - f (p.1 + dx, p.2)| ≤ M₂ * (l : ℝ) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have htri := abs_add_le (f (p.1 + dx, p.2 + l + 1) - f (p.1 + dx, p.2 + l))
        (f (p.1 + dx, p.2 + l) - f (p.1 + dx, p.2))
      have hstep := h2 (p.1 + dx, p.2 + l)
      have heq : f (p.1 + dx, p.2 + (l + 1)) - f (p.1 + dx, p.2) =
          (f (p.1 + dx, p.2 + l + 1) - f (p.1 + dx, p.2 + l)) +
          (f (p.1 + dx, p.2 + l) - f (p.1 + dx, p.2)) := by
        rw [Nat.add_assoc]; ring
      rw [heq, Nat.cast_succ]
      linarith
  have hcomb : f (p.1 + dx, p.2 + dy) - f p =
      (f (p.1 + dx, p.2 + dy) - f (p.1 + dx, p.2)) + (f (p.1 + dx, p.2) - f p) := by ring
  rw [hcomb]
  linarith [abs_add_le (f (p.1 + dx, p.2 + dy) - f (p.1 + dx, p.2)) (f (p.1 + dx, p.2) - f p),
    hx dx, hy dy]

private lemma finset_sum_sdiff_split {ι : Type*} [DecidableEq ι] (S T : Finset ι) (f : ι → ℕ)
    (hTS : T ⊆ S) : ∑ x ∈ S, f x = (∑ x ∈ S \ T, f x) + ∑ x ∈ T, f x := by
  rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hTS]

/-- **Theorem 21 (`bivariate_stein_second_diff_bound`).**
Exact finite bivariate Chen–Stein second-difference bound (exact core of `paper.tex` eq. (2769)):
under uniform second-difference bounds `‖Δ_i Δ_j g‖_∞ ≤ M_{ij}` (`i, j ∈ {1, 2}`) and local
dependency neighborhoods `nbrAA, nbrAB, nbrBA, nbrBB` (with `α ∈ nbrAA α`, `β ∈ nbrBB β`) such that
the exterior count `W_α` is independent of `I_α` (resp. `W_β` of `J_β`) in expectation,
`|𝔼[𝒜_{μ_a, μ_b} g(W)]|` is bounded by the exact sum over the four type pairs `(a,a), (a,b), (b,a), (b,b)`
of `M_{ij}` times `(∑_{u ∼ v} p_u p_v + ∑_{u ∼ v, u ≠ v} 𝔼[I_u I_v])`. -/
theorem bivariate_stein_second_diff_bound {Ω ιA ιB : Type*} [Fintype Ω]
    [DecidableEq ιA] [DecidableEq ιB]
    (μ : FinProbSpace Ω)
    (Sa : Finset ιA) (Sb : Finset ιB)
    (I : ιA → Ω → ℕ) (J : ιB → Ω → ℕ)
    (hI01 : ∀ α ∈ Sa, ∀ ω, I α ω = 0 ∨ I α ω = 1)
    (hJ01 : ∀ β ∈ Sb, ∀ ω, J β ω = 0 ∨ J β ω = 1)
    (nbrAA : ιA → Finset ιA) (nbrAB : ιA → Finset ιB)
    (nbrBA : ιB → Finset ιA) (nbrBB : ιB → Finset ιB)
    (hAA_sub : ∀ α ∈ Sa, nbrAA α ⊆ Sa) (hAA_self : ∀ α ∈ Sa, α ∈ nbrAA α)
    (hAB_sub : ∀ α ∈ Sa, nbrAB α ⊆ Sb)
    (hBA_sub : ∀ β ∈ Sb, nbrBA β ⊆ Sa)
    (hBB_sub : ∀ β ∈ Sb, nbrBB β ⊆ Sb) (hBB_self : ∀ β ∈ Sb, β ∈ nbrBB β)
    (g : ℕ × ℕ → ℝ) (M₁₁ M₁₂ M₂₁ M₂₂ : ℝ)
    (hM₁₁ : ∀ p, |bivarDiff1 g (p.1 + 1, p.2) - bivarDiff1 g p| ≤ M₁₁)
    (hM₁₂ : ∀ p, |bivarDiff1 g (p.1, p.2 + 1) - bivarDiff1 g p| ≤ M₁₂)
    (hM₂₁ : ∀ p, |bivarDiff2 g (p.1 + 1, p.2) - bivarDiff2 g p| ≤ M₂₁)
    (hM₂₂ : ∀ p, |bivarDiff2 g (p.1, p.2 + 1) - bivarDiff2 g p| ≤ M₂₂)
    (hindA : ∀ α ∈ Sa,
      μ.E (fun ω => (I α ω : ℝ) *
          bivarDiff1 g (∑ α' ∈ Sa \ nbrAA α, I α' ω, ∑ β' ∈ Sb \ nbrAB α, J β' ω)) =
        μ.E (fun ω => (I α ω : ℝ)) *
        μ.E (fun ω => bivarDiff1 g (∑ α' ∈ Sa \ nbrAA α, I α' ω, ∑ β' ∈ Sb \ nbrAB α, J β' ω)))
    (hindB : ∀ β ∈ Sb,
      μ.E (fun ω => (J β ω : ℝ) *
          bivarDiff2 g (∑ α' ∈ Sa \ nbrBA β, I α' ω, ∑ β' ∈ Sb \ nbrBB β, J β' ω)) =
        μ.E (fun ω => (J β ω : ℝ)) *
        μ.E (fun ω => bivarDiff2 g (∑ α' ∈ Sa \ nbrBA β, I α' ω, ∑ β' ∈ Sb \ nbrBB β, J β' ω))) :
    let W : Ω → ℕ × ℕ := fun ω => (∑ α ∈ Sa, I α ω, ∑ β ∈ Sb, J β ω)
    let pA : ιA → ℝ := fun α => μ.E (fun ω => (I α ω : ℝ))
    let pB : ιB → ℝ := fun β => μ.E (fun ω => (J β ω : ℝ))
    |μ.E (fun ω => bivarSteinOp (∑ α ∈ Sa, pA α) (∑ β ∈ Sb, pB β) g (W ω))| ≤
      M₁₁ * ((∑ α ∈ Sa, ∑ α' ∈ nbrAA α, pA α * pA α') +
             (∑ α ∈ Sa, ∑ α' ∈ (nbrAA α).erase α, μ.E (fun ω => (I α ω : ℝ) * (I α' ω : ℝ)))) +
      M₁₂ * ((∑ α ∈ Sa, ∑ β' ∈ nbrAB α, pA α * pB β') +
             (∑ α ∈ Sa, ∑ β' ∈ nbrAB α, μ.E (fun ω => (I α ω : ℝ) * (J β' ω : ℝ)))) +
      M₂₁ * ((∑ β ∈ Sb, ∑ α' ∈ nbrBA β, pB β * pA α') +
             (∑ β ∈ Sb, ∑ α' ∈ nbrBA β, μ.E (fun ω => (J β ω : ℝ) * (I α' ω : ℝ)))) +
      M₂₂ * ((∑ β ∈ Sb, ∑ β' ∈ nbrBB β, pB β * pB β') +
             (∑ β ∈ Sb, ∑ β' ∈ (nbrBB β).erase β, μ.E (fun ω => (J β ω : ℝ) * (J β' ω : ℝ)))) := by
  intro W pA pB
  set WdelA : ιA → Ω → ℕ × ℕ :=
    fun α ω => (∑ α' ∈ Sa \ nbrAA α, I α' ω, ∑ β' ∈ Sb \ nbrAB α, J β' ω)
  set WdelB : ιB → Ω → ℕ × ℕ :=
    fun β ω => (∑ α' ∈ Sa \ nbrBA β, I α' ω, ∑ β' ∈ Sb \ nbrBB β, J β' ω)
  rw [bivariate_stein_local_neighborhood_identity μ Sa Sb I J WdelA WdelB g hindA hindB]
  have hpA_nn : ∀ α, 0 ≤ pA α := fun α => μ.E_nonneg (fun ω => Nat.cast_nonneg _)
  have hpB_nn : ∀ β, 0 ≤ pB β := fun β => μ.E_nonneg (fun ω => Nat.cast_nonneg _)
  -- Bound the type-A sum
  have hboundA :
      |∑ α ∈ Sa,
        (pA α * μ.E (fun ω => bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω)) -
         μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω))))| ≤
      M₁₁ * ((∑ α ∈ Sa, ∑ α' ∈ nbrAA α, pA α * pA α') +
             (∑ α ∈ Sa, ∑ α' ∈ (nbrAA α).erase α, μ.E (fun ω => (I α ω : ℝ) * (I α' ω : ℝ)))) +
      M₁₂ * ((∑ α ∈ Sa, ∑ β' ∈ nbrAB α, pA α * pB β') +
             (∑ α ∈ Sa, ∑ β' ∈ nbrAB α, μ.E (fun ω => (I α ω : ℝ) * (J β' ω : ℝ)))) := by
    have hptA : ∀ α ∈ Sa,
        |pA α * μ.E (fun ω => bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω)) -
         μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω)))| ≤
        M₁₁ * (∑ α' ∈ nbrAA α, pA α * pA α' +
               ∑ α' ∈ (nbrAA α).erase α, μ.E (fun ω => (I α ω : ℝ) * (I α' ω : ℝ))) +
        M₁₂ * (∑ β' ∈ nbrAB α, pA α * pB β' +
               ∑ β' ∈ nbrAB α, μ.E (fun ω => (I α ω : ℝ) * (J β' ω : ℝ))) := by
      intro α hα
      have h1 : |μ.E (fun ω => bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω))| ≤
          M₁₁ * (∑ α' ∈ nbrAA α, pA α') + M₁₂ * (∑ β' ∈ nbrAB α, pB β') := by
        calc |μ.E (fun ω => bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω))|
            ≤ μ.E (fun ω => |bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω)|) :=
              (finProb_L1_le_L2 μ _).1
          _ ≤ μ.E (fun ω => M₁₁ * ((∑ α' ∈ nbrAA α, I α' ω : ℕ) : ℝ) +
                M₁₂ * ((∑ β' ∈ nbrAB α, J β' ω : ℕ) : ℝ)) := by
              refine μ.E_mono (fun ω => ?_)
              have hW1 : (W ω).1 = (WdelA α ω).1 + ∑ α' ∈ nbrAA α, I α' ω :=
                finset_sum_sdiff_split Sa (nbrAA α) (fun α' => I α' ω) (hAA_sub α hα)
              have hW2 : (W ω).2 = (WdelA α ω).2 + ∑ β' ∈ nbrAB α, J β' ω :=
                finset_sum_sdiff_split Sb (nbrAB α) (fun β' => J β' ω) (hAB_sub α hα)
              have hWeq : W ω = ((WdelA α ω).1 + ∑ α' ∈ nbrAA α, I α' ω,
                  (WdelA α ω).2 + ∑ β' ∈ nbrAB α, J β' ω) := Prod.ext hW1 hW2
              rw [hWeq]
              exact bivar_lip_telescope (bivarDiff1 g) M₁₁ M₁₂ hM₁₁ hM₁₂ (WdelA α ω) _ _
          _ = M₁₁ * (∑ α' ∈ nbrAA α, pA α') + M₁₂ * (∑ β' ∈ nbrAB α, pB β') := by
              rw [μ.E_add, μ.E_const_mul, μ.E_const_mul]
              congr 1
              · congr 1
                unfold FinProbSpace.E
                simp_rw [Nat.cast_sum, Finset.mul_sum]
                exact Finset.sum_comm
              · congr 1
                unfold FinProbSpace.E
                simp_rw [Nat.cast_sum, Finset.mul_sum]
                exact Finset.sum_comm
      have h2 : |μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω)))| ≤
          M₁₁ * (∑ α' ∈ (nbrAA α).erase α, μ.E (fun ω => (I α ω : ℝ) * (I α' ω : ℝ))) +
          M₁₂ * (∑ β' ∈ nbrAB α, μ.E (fun ω => (I α ω : ℝ) * (J β' ω : ℝ))) := by
        calc |μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω)))|
            ≤ μ.E (fun ω => |(I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω))|) :=
              (finProb_L1_le_L2 μ _).1
          _ ≤ μ.E (fun ω => M₁₁ * ((I α ω : ℝ) * ((∑ α' ∈ (nbrAA α).erase α, I α' ω : ℕ) : ℝ)) +
                M₁₂ * ((I α ω : ℝ) * ((∑ β' ∈ nbrAB α, J β' ω : ℕ) : ℝ))) := by
              refine μ.E_mono (fun ω => ?_)
              rcases hI01 α hα ω with h0 | h1v
              · simp [h0]
              · rw [h1v, Nat.cast_one, one_mul, one_mul, one_mul]
                have hW1 : (W ω).1 - 1 = (WdelA α ω).1 + ∑ α' ∈ (nbrAA α).erase α, I α' ω := by
                  have hs := finset_sum_sdiff_split Sa (nbrAA α) (fun α' => I α' ω) (hAA_sub α hα)
                  have he := (Finset.add_sum_erase (nbrAA α) (fun α' => I α' ω) (hAA_self α hα)).symm
                  dsimp only [W, WdelA]
                  rw [hs, he, h1v]
                  omega
                have hW2 : (W ω).2 = (WdelA α ω).2 + ∑ β' ∈ nbrAB α, J β' ω :=
                  finset_sum_sdiff_split Sb (nbrAB α) (fun β' => J β' ω) (hAB_sub α hα)
                rw [hW1, hW2]
                exact bivar_lip_telescope (bivarDiff1 g) M₁₁ M₁₂ hM₁₁ hM₁₂ (WdelA α ω) _ _
          _ = M₁₁ * (∑ α' ∈ (nbrAA α).erase α, μ.E (fun ω => (I α ω : ℝ) * (I α' ω : ℝ))) +
              M₁₂ * (∑ β' ∈ nbrAB α, μ.E (fun ω => (I α ω : ℝ) * (J β' ω : ℝ))) := by
              rw [μ.E_add, μ.E_const_mul, μ.E_const_mul]
              congr 1
              · congr 1
                unfold FinProbSpace.E
                simp_rw [Nat.cast_sum, Finset.mul_sum]
                exact Finset.sum_comm
              · congr 1
                unfold FinProbSpace.E
                simp_rw [Nat.cast_sum, Finset.mul_sum]
                exact Finset.sum_comm
      have htri := abs_sub (pA α * μ.E (fun ω => bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω)))
        (μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω))))
      rw [abs_mul, abs_of_nonneg (hpA_nn α)] at htri
      have h1' := mul_le_mul_of_nonneg_left h1 (hpA_nn α)
      have hdist1 : pA α * (M₁₁ * ∑ α' ∈ nbrAA α, pA α' + M₁₂ * ∑ β' ∈ nbrAB α, pB β') =
          M₁₁ * (∑ α' ∈ nbrAA α, pA α * pA α') + M₁₂ * (∑ β' ∈ nbrAB α, pA α * pB β') := by
        simp only [mul_add, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    calc |∑ α ∈ Sa, _|
        ≤ ∑ α ∈ Sa, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ Sa, _ := Finset.sum_le_sum hptA
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Bound the type-B sum symmetrically
  have hboundB :
      |∑ β ∈ Sb,
        (pB β * μ.E (fun ω => bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω)) -
         μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω))))| ≤
      M₂₁ * ((∑ β ∈ Sb, ∑ α' ∈ nbrBA β, pB β * pA α') +
             (∑ β ∈ Sb, ∑ α' ∈ nbrBA β, μ.E (fun ω => (J β ω : ℝ) * (I α' ω : ℝ)))) +
      M₂₂ * ((∑ β ∈ Sb, ∑ β' ∈ nbrBB β, pB β * pB β') +
             (∑ β ∈ Sb, ∑ β' ∈ (nbrBB β).erase β, μ.E (fun ω => (J β ω : ℝ) * (J β' ω : ℝ)))) := by
    have hptB : ∀ β ∈ Sb,
        |pB β * μ.E (fun ω => bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω)) -
         μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω)))| ≤
        M₂₁ * (∑ α' ∈ nbrBA β, pB β * pA α' +
               ∑ α' ∈ nbrBA β, μ.E (fun ω => (J β ω : ℝ) * (I α' ω : ℝ))) +
        M₂₂ * (∑ β' ∈ nbrBB β, pB β * pB β' +
               ∑ β' ∈ (nbrBB β).erase β, μ.E (fun ω => (J β ω : ℝ) * (J β' ω : ℝ))) := by
      intro β hβ
      have h1 : |μ.E (fun ω => bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω))| ≤
          M₂₁ * (∑ α' ∈ nbrBA β, pA α') + M₂₂ * (∑ β' ∈ nbrBB β, pB β') := by
        calc |μ.E (fun ω => bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω))|
            ≤ μ.E (fun ω => |bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω)|) :=
              (finProb_L1_le_L2 μ _).1
          _ ≤ μ.E (fun ω => M₂₁ * ((∑ α' ∈ nbrBA β, I α' ω : ℕ) : ℝ) +
                M₂₂ * ((∑ β' ∈ nbrBB β, J β' ω : ℕ) : ℝ)) := by
              refine μ.E_mono (fun ω => ?_)
              have hW1 : (W ω).1 = (WdelB β ω).1 + ∑ α' ∈ nbrBA β, I α' ω :=
                finset_sum_sdiff_split Sa (nbrBA β) (fun α' => I α' ω) (hBA_sub β hβ)
              have hW2 : (W ω).2 = (WdelB β ω).2 + ∑ β' ∈ nbrBB β, J β' ω :=
                finset_sum_sdiff_split Sb (nbrBB β) (fun β' => J β' ω) (hBB_sub β hβ)
              have hWeq : W ω = ((WdelB β ω).1 + ∑ α' ∈ nbrBA β, I α' ω,
                  (WdelB β ω).2 + ∑ β' ∈ nbrBB β, J β' ω) := Prod.ext hW1 hW2
              rw [hWeq]
              exact bivar_lip_telescope (bivarDiff2 g) M₂₁ M₂₂ hM₂₁ hM₂₂ (WdelB β ω) _ _
          _ = M₂₁ * (∑ α' ∈ nbrBA β, pA α') + M₂₂ * (∑ β' ∈ nbrBB β, pB β') := by
              rw [μ.E_add, μ.E_const_mul, μ.E_const_mul]
              congr 1
              · congr 1
                unfold FinProbSpace.E
                simp_rw [Nat.cast_sum, Finset.mul_sum]
                exact Finset.sum_comm
              · congr 1
                unfold FinProbSpace.E
                simp_rw [Nat.cast_sum, Finset.mul_sum]
                exact Finset.sum_comm
      have h2 : |μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω)))| ≤
          M₂₁ * (∑ α' ∈ nbrBA β, μ.E (fun ω => (J β ω : ℝ) * (I α' ω : ℝ))) +
          M₂₂ * (∑ β' ∈ (nbrBB β).erase β, μ.E (fun ω => (J β ω : ℝ) * (J β' ω : ℝ))) := by
        calc |μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω)))|
            ≤ μ.E (fun ω => |(J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω))|) :=
              (finProb_L1_le_L2 μ _).1
          _ ≤ μ.E (fun ω => M₂₁ * ((J β ω : ℝ) * ((∑ α' ∈ nbrBA β, I α' ω : ℕ) : ℝ)) +
                M₂₂ * ((J β ω : ℝ) * ((∑ β' ∈ (nbrBB β).erase β, J β' ω : ℕ) : ℝ))) := by
              refine μ.E_mono (fun ω => ?_)
              rcases hJ01 β hβ ω with h0 | h1v
              · simp [h0]
              · rw [h1v, Nat.cast_one, one_mul, one_mul, one_mul]
                have hW1 : (W ω).1 = (WdelB β ω).1 + ∑ α' ∈ nbrBA β, I α' ω :=
                  finset_sum_sdiff_split Sa (nbrBA β) (fun α' => I α' ω) (hBA_sub β hβ)
                have hW2 : (W ω).2 - 1 = (WdelB β ω).2 + ∑ β' ∈ (nbrBB β).erase β, J β' ω := by
                  have hs := finset_sum_sdiff_split Sb (nbrBB β) (fun β' => J β' ω) (hBB_sub β hβ)
                  have he := (Finset.add_sum_erase (nbrBB β) (fun β' => J β' ω) (hBB_self β hβ)).symm
                  dsimp only [W, WdelB]
                  rw [hs, he, h1v]
                  omega
                rw [hW1, hW2]
                exact bivar_lip_telescope (bivarDiff2 g) M₂₁ M₂₂ hM₂₁ hM₂₂ (WdelB β ω) _ _
          _ = M₂₁ * (∑ α' ∈ nbrBA β, μ.E (fun ω => (J β ω : ℝ) * (I α' ω : ℝ))) +
              M₂₂ * (∑ β' ∈ (nbrBB β).erase β, μ.E (fun ω => (J β ω : ℝ) * (J β' ω : ℝ))) := by
              rw [μ.E_add, μ.E_const_mul, μ.E_const_mul]
              congr 1
              · congr 1
                unfold FinProbSpace.E
                simp_rw [Nat.cast_sum, Finset.mul_sum]
                exact Finset.sum_comm
              · congr 1
                unfold FinProbSpace.E
                simp_rw [Nat.cast_sum, Finset.mul_sum]
                exact Finset.sum_comm
      have htri := abs_sub (pB β * μ.E (fun ω => bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω)))
        (μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω))))
      rw [abs_mul, abs_of_nonneg (hpB_nn β)] at htri
      have h1' := mul_le_mul_of_nonneg_left h1 (hpB_nn β)
      have hdist1 : pB β * (M₂₁ * ∑ α' ∈ nbrBA β, pA α' + M₂₂ * ∑ β' ∈ nbrBB β, pB β') =
          M₂₁ * (∑ α' ∈ nbrBA β, pB β * pA α') + M₂₂ * (∑ β' ∈ nbrBB β, pB β * pB β') := by
        simp only [mul_add, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    calc |∑ β ∈ Sb, _|
        ≤ ∑ β ∈ Sb, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ β ∈ Sb, _ := Finset.sum_le_sum hptB
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [abs_add_le
    (∑ α ∈ Sa, (pA α * μ.E (fun ω => bivarDiff1 g (W ω) - bivarDiff1 g (WdelA α ω)) -
      μ.E (fun ω => (I α ω : ℝ) * (bivarDiff1 g ((W ω).1 - 1, (W ω).2) - bivarDiff1 g (WdelA α ω)))))
    (∑ β ∈ Sb, (pB β * μ.E (fun ω => bivarDiff2 g (W ω) - bivarDiff2 g (WdelB β ω)) -
      μ.E (fun ω => (J β ω : ℝ) * (bivarDiff2 g ((W ω).1, (W ω).2 - 1) - bivarDiff2 g (WdelB β ω)))))]

/-- Linearised moving-origin quenched score `R_lin(k) = F_0 + B_n (k - k_b(j)) - r_eff (j - j_0) + (k_0 / μ_b)(N_b - μ_b)`
and its exact root `K_lin^+ = k_b(j) + max(0, -R_0 / B_n)` (`paper.tex` lines 2722–2727 & 2874). -/
noncomputable def gbplusBoundaryScore (F₀ r_eff j j₀ k₀ μ_b N_b : ℝ) : ℝ :=
  F₀ - r_eff * (j - j₀) + (k₀ / μ_b) * (N_b - μ_b)

noncomputable def gbplusLinearizedRoot (n b B_n F₀ r_eff j j₀ k₀ μ_b N_b : ℝ) : ℝ :=
  (n - j) / b + max 0 (-(gbplusBoundaryScore F₀ r_eff j j₀ k₀ μ_b N_b) / B_n)

/-- **Theorem 22 (`gbplus_linearized_max_root_identity`).**
Exact `(GB+)` bivariate max-root formula (`paper.tex` line 2874) and exact nonnegative-margin root
pinning (`paper.tex` line 2878):
1. Whenever `R_0 ≥ 0` and `B_n > 0`, `K_lin^+ = k_b(j) = (n - j) / b` identically (and `K_lin^+`
   is the exact minimum of `{k ≥ k_b(j) : R_0 + B_n (k - k_b(j)) ≥ 0}`).
2. In standardized variables `G = (j - j_0) / √μ_a`, `T = (N_b - μ_b) / √μ_b`, `u = F_0 / Σ_0`,
   `ρ = r_eff √μ_a / Σ_0`, `σ_col = Σ_0 / B_n`, with `Σ_0 = √(r_eff² μ_a + k_0² / μ_b)`:
   `(K_lin^+ - k_base) / σ_col = -(B_n / (b r_eff)) ρ G + max(0, ρ G - √(1 - ρ²) T - u)`. -/
theorem gbplus_linearized_max_root_identity
    (n b B_n F₀ r_eff j j₀ k₀ μ_a μ_b N_b : ℝ)
    (hb : 0 < b) (hBn : 0 < B_n) (hreff : 0 < r_eff) (hk₀ : 0 < k₀)
    (hμa : 0 < μ_a) (hμb : 0 < μ_b) :
    let R₀ := gbplusBoundaryScore F₀ r_eff j j₀ k₀ μ_b N_b
    let K := gbplusLinearizedRoot n b B_n F₀ r_eff j j₀ k₀ μ_b N_b
    let S₀ := Real.sqrt (r_eff ^ 2 * μ_a + k₀ ^ 2 / μ_b)
    let ρ := r_eff * Real.sqrt μ_a / S₀
    let G := (j - j₀) / Real.sqrt μ_a
    let T := (N_b - μ_b) / Real.sqrt μ_b
    let u := F₀ / S₀
    let k_base := (n - j₀) / b
    let σ_col := S₀ / B_n
    -- (1) Exact root characterization: K is the least k ≥ (n - j)/b with R₀ + B_n (k - (n - j)/b) ≥ 0
    ((n - j) / b ≤ K ∧ 0 ≤ R₀ + B_n * (K - (n - j) / b) ∧
      ∀ k : ℝ, (n - j) / b ≤ k → 0 ≤ R₀ + B_n * (k - (n - j) / b) → K ≤ k) ∧
    -- (2) Nonnegative quenched margin pins K = (n - j) / b identically
    (0 ≤ R₀ → K = (n - j) / b) ∧
    -- (3) Exact standardized bivariate max-root formula (paper.tex line 2874)
    ((K - k_base) / σ_col =
      -(B_n / (b * r_eff)) * ρ * G + max 0 (ρ * G - Real.sqrt (1 - ρ ^ 2) * T - u)) := by
  intro R₀ K S₀ ρ G T u k_base σ_col
  have hS_sq_pos : 0 < r_eff ^ 2 * μ_a + k₀ ^ 2 / μ_b := by positivity
  have hS_pos : 0 < S₀ := Real.sqrt_pos.mpr hS_sq_pos
  have hS_sq : S₀ ^ 2 = r_eff ^ 2 * μ_a + k₀ ^ 2 / μ_b := Real.sq_sqrt (le_of_lt hS_sq_pos)
  have hsqrt_a_pos : 0 < Real.sqrt μ_a := Real.sqrt_pos.mpr hμa
  have hsqrt_b_pos : 0 < Real.sqrt μ_b := Real.sqrt_pos.mpr hμb
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only [K, gbplusLinearizedRoot]
    linarith [le_max_left (0 : ℝ) (-R₀ / B_n)]
  · dsimp only [K, gbplusLinearizedRoot]
    have h1 : -R₀ / B_n ≤ max 0 (-R₀ / B_n) := le_max_right _ _
    have h2 : -R₀ ≤ B_n * max 0 (-R₀ / B_n) := (div_le_iff₀' hBn).mp h1
    linarith
  · intro k hk hscore
    dsimp only [K, gbplusLinearizedRoot]
    have h1 : -R₀ / B_n ≤ k - (n - j) / b := by
      rw [div_le_iff₀ hBn]; linarith
    have h2 : max 0 (-R₀ / B_n) ≤ k - (n - j) / b := max_le (by linarith) h1
    linarith
  · intro hR0
    dsimp only [K, gbplusLinearizedRoot]
    have hle : -R₀ / B_n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hBn)
    rw [max_eq_left hle, add_zero]
  · -- Compute √(1 - ρ²) = (k₀ / √μ_b) / S₀
    have h1mρ2 : 1 - ρ ^ 2 = ((k₀ / Real.sqrt μ_b) / S₀) ^ 2 := by
      dsimp only [ρ]
      have hsq_a : Real.sqrt μ_a ^ 2 = μ_a := Real.sq_sqrt (le_of_lt hμa)
      have hsq_b : Real.sqrt μ_b ^ 2 = μ_b := Real.sq_sqrt (le_of_lt hμb)
      field_simp [ne_of_gt hS_pos, ne_of_gt hsqrt_b_pos]
      rw [hsq_a, hsq_b, hS_sq]
      field_simp [ne_of_gt hμb]
      ring
    have hsqrt_1mρ2 : Real.sqrt (1 - ρ ^ 2) = (k₀ / Real.sqrt μ_b) / S₀ := by
      rw [h1mρ2, Real.sqrt_sq (by positivity)]
    have hR0_std : -R₀ / S₀ = ρ * G - Real.sqrt (1 - ρ ^ 2) * T - u := by
      rw [hsqrt_1mρ2]
      dsimp only [R₀, gbplusBoundaryScore, ρ, G, T, u]
      have hsq_b : Real.sqrt μ_b ^ 2 = μ_b := Real.sq_sqrt (le_of_lt hμb)
      field_simp [ne_of_gt hS_pos, ne_of_gt hsqrt_a_pos, ne_of_gt hsqrt_b_pos, ne_of_gt hμb]
      rw [hsq_b]
      ring
    have hshift : ((n - j) / b - k_base) / σ_col = -(B_n / (b * r_eff)) * ρ * G := by
      dsimp only [k_base, σ_col, ρ, G]
      field_simp [ne_of_gt hb, ne_of_gt hBn, ne_of_gt hreff, ne_of_gt hS_pos, ne_of_gt hsqrt_a_pos]
      ring
    have hmax_scale : max 0 (-R₀ / B_n) / σ_col = max 0 (-R₀ / S₀) := by
      have hσ_pos : 0 < σ_col := div_pos hS_pos hBn
      by_cases hsign : -R₀ ≤ 0
      · have h1 : -R₀ / B_n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hsign (le_of_lt hBn)
        have h2 : -R₀ / S₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hsign (le_of_lt hS_pos)
        rw [max_eq_left h1, max_eq_left h2, zero_div]
      · have hpos : 0 ≤ -R₀ := by linarith
        have h1 : 0 ≤ -R₀ / B_n := div_nonneg hpos (le_of_lt hBn)
        have h2 : 0 ≤ -R₀ / S₀ := div_nonneg hpos (le_of_lt hS_pos)
        rw [max_eq_right h1, max_eq_right h2]
        dsimp only [σ_col]
        field_simp [ne_of_gt hBn, ne_of_gt hS_pos]
    dsimp only [K, gbplusLinearizedRoot]
    calc ((n - j) / b + max 0 (-R₀ / B_n) - k_base) / σ_col
        = ((n - j) / b - k_base) / σ_col + max 0 (-R₀ / B_n) / σ_col := by ring
      _ = -(B_n / (b * r_eff)) * ρ * G + max 0 (ρ * G - Real.sqrt (1 - ρ ^ 2) * T - u) := by
          rw [hshift, hmax_scale, hR0_std]

/-- **Theorem 23 (`chromatic_top_packing_ceiling_lower`).**
Exact deterministic packing lower bound over genuine `SimpleGraph (Fin n)` and Mathlib's
`G.chromaticNumber` (core of both `thm:gbplus-front` (d) and `prop:L7-vertical-branch`):
if `b ≥ 1`, every independent set of `G` has size `≤ b + 1`, and every pairwise-disjoint family of
independent `(b + 1)`-sets of `G` has cardinality `≤ ν_a`, then
`(⌈((n : ℝ) - ν_a) / b⌉₊ : ℕ∞) ≤ G.chromaticNumber`. -/
theorem chromatic_top_packing_ceiling_lower {n b ν_a : ℕ} (hb : 0 < b)
    (G : SimpleGraph (Fin n))
    (hα : ∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) → S.card ≤ b + 1)
    (hpack : ∀ M : Finset (Finset (Fin n)),
      (∀ S ∈ M, G.IsIndepSet (S : Set (Fin n)) ∧ S.card = b + 1) →
      (M : Set (Finset (Fin n))).PairwiseDisjoint id →
      M.card ≤ ν_a) :
    ((Nat.ceil (((n : ℝ) - (ν_a : ℝ)) / (b : ℝ)) : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  -- Use G.chromaticNumber = ⨅ (k : ℕ) (_ : G.Colorable k), (k : ℕ∞)
  rw [SimpleGraph.chromaticNumber]
  refine le_iInf (fun k => le_iInf (fun hk => ?_))
  rcases hk with ⟨c⟩
  -- Partition Fin n into color classes C i = {v | c v = i}
  let C : Fin k → Finset (Fin n) := fun i => Finset.univ.filter (fun v => c v = i)
  have hC_indep : ∀ i : Fin k, G.IsIndepSet (C i : Set (Fin n)) := by
    intro i u hu v hv huv hadj
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    have hcv : c v = i := (Finset.mem_filter.mp hv).2
    exact c.valid hadj (hcu.trans hcv.symm)
  have hC_le : ∀ i : Fin k, (C i).card ≤ b + 1 := fun i => hα (C i) (hC_indep i)
  -- Top color classes of size b + 1 form a pairwise-disjoint family of independent (b + 1)-sets
  let topIdx : Finset (Fin k) := Finset.univ.filter (fun i => (C i).card = b + 1)
  let M : Finset (Finset (Fin n)) := topIdx.image C
  have hC_injOn : Set.InjOn C (topIdx : Set (Fin k)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hpos : 0 < (C i₁).card := by
      have hcard : (C i₁).card = b + 1 := (Finset.mem_filter.mp hi₁).2
      omega
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    have hv2 : v ∈ C i₂ := heq ▸ hv
    exact (Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hv2).2
  have hM_card : M.card = topIdx.card := Finset.card_image_of_injOn hC_injOn
  have hM_valid : ∀ S ∈ M, G.IsIndepSet (S : Set (Fin n)) ∧ S.card = b + 1 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
    exact ⟨hC_indep i, (Finset.mem_filter.mp hi).2⟩
  have hM_disj : (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr (fun v hv₁ hv₂ => ?_)
    exact hi_ne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have htop_le : topIdx.card ≤ ν_a := by
    rw [← hM_card]
    exact hpack M hM_valid hM_disj
  -- Count vertices across all k color classes: n = ∑_i |C i| ≤ k * b + |topIdx| ≤ k * b + ν_a
  have hsum_n : n = ∑ i : Fin k, (C i).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin k))) (f := fun v => c v) (fun _ _ => Finset.mem_univ _)
    simpa [C] using h
  have hsum_le : ∑ i : Fin k, (C i).card ≤ k * b + topIdx.card := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun i => (C i).card = b + 1)]
    have h1 : ∑ i ∈ topIdx, (C i).card = topIdx.card * (b + 1) := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
        Finset.sum_const, smul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬(C i).card = b + 1), (C i).card ≤
        (Finset.univ.filter (fun i : Fin k => ¬(C i).card = b + 1)).card * b := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬(C i).card = b + 1), (C i).card
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin k => ¬(C i).card = b + 1), b := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hle := hC_le i
            have hne := (Finset.mem_filter.mp hi).2
            omega
        _ = (Finset.univ.filter (fun i : Fin k => ¬(C i).card = b + 1)).card * b := by
            rw [Finset.sum_const, smul_eq_mul]
    have hcards : topIdx.card +
        (Finset.univ.filter (fun i : Fin k => ¬(C i).card = b + 1)).card = k := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
        (fun i => (C i).card = b + 1) (fun _ => (1 : ℕ))
      simpa [topIdx] using h
    change (∑ i ∈ topIdx, (C i).card) + _ ≤ _
    have hcalc : topIdx.card * (b + 1) +
        (Finset.univ.filter (fun i : Fin k => ¬(C i).card = b + 1)).card * b =
        (topIdx.card + (Finset.univ.filter (fun i : Fin k => ¬(C i).card = b + 1)).card) * b +
        topIdx.card := by ring
    rw [hcards] at hcalc
    omega
  have hn_le : n ≤ k * b + ν_a := by omega
  -- Convert n ≤ k * b + ν_a into ⌈(n - ν_a) / b⌉₊ ≤ k
  have hceil_le : Nat.ceil (((n : ℝ) - (ν_a : ℝ)) / (b : ℝ)) ≤ k := by
    refine Nat.ceil_le.mpr ?_
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [div_le_iff₀ hbpos]
    have hnR : (n : ℝ) ≤ (k : ℝ) * (b : ℝ) + (ν_a : ℝ) := by exact_mod_cast hn_le
    linarith
  exact_mod_cast hceil_le

/-- **Theorem 24 (`gbplus_saturation_ceiling_pin`).**
Exact deterministic `(GB+)` ceiling-integer saturation sandwich over genuine `SimpleGraph (Fin n)`
and Mathlib's `G.chromaticNumber` (`thm:gbplus-front` (d), eq. (471)):
when `α(G) ≤ b + 1`, the top-layer count `N_a` bounds every disjoint `(b + 1)`-packing and is
realized by a pairwise-disjoint family `M` of `N_a` independent `(b + 1)`-sets, the quenched margin
`R_0 ≥ 0` pins the linearised max-root `K_lin^+ = (n - N_a) / b`, and the residual induced graph
`G[R]` (`R = [n] \ ⋃ M`) is `⌈|R| / b⌉₊`-colorable, then `G.chromaticNumber` is deterministically
pinned to the exact ceiling integer:
`G.chromaticNumber = (⌈(n - N_a) / b⌉₊ : ℕ∞) = (⌈K_lin^+⌉₊ : ℕ∞)`. -/
theorem gbplus_saturation_ceiling_pin {n b N_a : ℕ} (hb : 0 < b)
    (G : SimpleGraph (Fin n))
    (hα : ∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) → S.card ≤ b + 1)
    (hpack_ub : ∀ M' : Finset (Finset (Fin n)),
      (∀ S ∈ M', G.IsIndepSet (S : Set (Fin n)) ∧ S.card = b + 1) →
      (M' : Set (Finset (Fin n))).PairwiseDisjoint id →
      M'.card ≤ N_a)
    (M : Finset (Finset (Fin n)))
    (hM_card : M.card = N_a)
    (hM_valid : ∀ S ∈ M, G.IsIndepSet (S : Set (Fin n)) ∧ S.card = b + 1)
    (hM_disj : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hres_col : (G.induce ((Finset.univ \ M.biUnion id : Finset (Fin n)) : Set (Fin n))).Colorable
      (Nat.ceil (((Finset.univ \ M.biUnion id : Finset (Fin n)).card : ℝ) / (b : ℝ))))
    -- Positive quenched-margin parameters matching K_lin^+ = (n - N_a) / b
    (B_n F₀ r_eff j₀ k₀ μ_b N_b : ℝ) (hBn : 0 < B_n)
    (hR0 : 0 ≤ gbplusBoundaryScore F₀ r_eff (N_a : ℝ) j₀ k₀ μ_b N_b) :
    G.chromaticNumber = ((Nat.ceil (((n : ℝ) - (N_a : ℝ)) / (b : ℝ)) : ℕ) : ℕ∞) ∧
    G.chromaticNumber =
      ((Nat.ceil (gbplusLinearizedRoot (n : ℝ) (b : ℝ) B_n F₀ r_eff (N_a : ℝ) j₀ k₀ μ_b N_b) : ℕ) : ℕ∞) := by
  set U : Finset (Fin n) := M.biUnion id
  set R : Finset (Fin n) := Finset.univ \ U
  set kR : ℕ := Nat.ceil ((R.card : ℝ) / (b : ℝ))
  -- Exact cardinality of U and R
  have hU_card : U.card = N_a * (b + 1) := by
    dsimp only [U]
    rw [Finset.card_biUnion (fun S₁ hS₁ S₂ hS₂ hne => hM_disj hS₁ hS₂ hne)]
    simp only [id]
    rw [Finset.sum_congr rfl (fun S hS => (hM_valid S hS).2), Finset.sum_const, smul_eq_mul, hM_card]
  have hU_le_n : N_a * (b + 1) ≤ n := by
    rw [← hU_card]
    have := Finset.card_le_univ U
    simpa using this
  have hR_card : R.card = n - N_a * (b + 1) := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
  -- Exact ceiling identity: N_a + ⌈(n - (b + 1) N_a) / b⌉₊ = ⌈(n - N_a) / b⌉₊
  have hceil_eq : N_a + kR = Nat.ceil (((n : ℝ) - (N_a : ℝ)) / (b : ℝ)) := by
    dsimp only [kR]
    rw [hR_card]
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hfrac : (((n - N_a * (b + 1) : ℕ) : ℝ) / (b : ℝ)) + (N_a : ℝ) =
        ((n : ℝ) - (N_a : ℝ)) / (b : ℝ) := by
      rw [Nat.cast_sub hU_le_n, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [ne_of_gt hbpos]
      ring
    rw [← hfrac]
    set x : ℝ := ((n - N_a * (b + 1) : ℕ) : ℝ) / (b : ℝ)
    apply le_antisymm
    · have h1 : (N_a : ℝ) ≤ x + (N_a : ℝ) := by linarith [show 0 ≤ x by positivity]
      have h2 : N_a ≤ Nat.ceil (x + (N_a : ℝ)) := by
        exact_mod_cast le_trans h1 (Nat.le_ceil _)
      have h3 : Nat.ceil x ≤ Nat.ceil (x + (N_a : ℝ)) - N_a := by
        refine Nat.ceil_le.mpr ?_
        rw [Nat.cast_sub h2]
        linarith [Nat.le_ceil (x + (N_a : ℝ))]
      omega
    · refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_add]
      linarith [Nat.le_ceil x]
  -- Build a proper (N_a + kR)-coloring of G from M and hres_col
  rcases hres_col with ⟨cR⟩
  have hM_equiv : M ≃ Fin N_a := M.equivFinOfCardEq hM_card
  have hcol_ub : G.Colorable (N_a + kR) := by
    -- Assign each vertex v ∈ U the index of its unique block in M, and v ∈ R color N_a + cR v
    let colorFn : Fin n → Fin (N_a + kR) := fun v =>
      if hv : v ∈ U then
        let S : M := ⟨Classical.choose (Finset.mem_biUnion.mp hv),
          (Classical.choose_spec (Finset.mem_biUnion.mp hv)).1⟩
        Fin.castAdd kR (hM_equiv S)
      else
        Fin.natAdd N_a (cR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
    refine ⟨SimpleGraph.Coloring.mk colorFn ?_⟩
    intro u v hadj heq
    dsimp only [colorFn] at heq
    split_ifs at heq with hu hv hv
    · -- Both u, v ∈ U: same block index ⇒ same block S ∈ M ⇒ contradicts G.IsIndepSet S
      have hfin_eq : hM_equiv ⟨Classical.choose (Finset.mem_biUnion.mp hu),
            (Classical.choose_spec (Finset.mem_biUnion.mp hu)).1⟩ =
          hM_equiv ⟨Classical.choose (Finset.mem_biUnion.mp hv),
            (Classical.choose_spec (Finset.mem_biUnion.mp hv)).1⟩ :=
        Fin.castAdd_injective N_a kR heq
      have hS_eq : Classical.choose (Finset.mem_biUnion.mp hu) =
          Classical.choose (Finset.mem_biUnion.mp hv) :=
        congrArg Subtype.val (hM_equiv.injective hfin_eq)
      have huS : u ∈ Classical.choose (Finset.mem_biUnion.mp hu) :=
        (Classical.choose_spec (Finset.mem_biUnion.mp hu)).2
      have hvS : v ∈ Classical.choose (Finset.mem_biUnion.mp hu) := by
        rw [hS_eq]; exact (Classical.choose_spec (Finset.mem_biUnion.mp hv)).2
      have hSmem : Classical.choose (Finset.mem_biUnion.mp hu) ∈ M :=
        (Classical.choose_spec (Finset.mem_biUnion.mp hu)).1
      exact (hM_valid _ hSmem).1 huS hvS (G.ne_of_adj hadj) hadj
    · -- u ∈ U, v ∉ U: disjoint color ranges Fin.castAdd vs Fin.natAdd
      have hlt : (Fin.castAdd kR (hM_equiv ⟨Classical.choose (Finset.mem_biUnion.mp hu),
            (Classical.choose_spec (Finset.mem_biUnion.mp hu)).1⟩)).val < N_a :=
        (hM_equiv _).isLt
      have hge : N_a ≤ (Fin.natAdd N_a (cR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)).val :=
        Nat.le_add_right N_a _
      have hval := congrArg Fin.val heq
      omega
    · -- u ∉ U, v ∈ U: disjoint color ranges
      have hlt : (Fin.castAdd kR (hM_equiv ⟨Classical.choose (Finset.mem_biUnion.mp hv),
            (Classical.choose_spec (Finset.mem_biUnion.mp hv)).1⟩)).val < N_a :=
        (hM_equiv _).isLt
      have hge : N_a ≤ (Fin.natAdd N_a (cR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩)).val :=
        Nat.le_add_right N_a _
      have hval := congrArg Fin.val heq
      omega
    · -- Both u, v ∈ R: contradicts properness of cR on G.induce R
      have hcR_eq : cR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩ =
          cR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ :=
        Fin.natAdd_injective kR N_a heq
      have hadjR : (G.induce (R : Set (Fin n))).Adj
          ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
          ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ := hadj
      exact cR.valid hadjR hcR_eq
  have hle : G.chromaticNumber ≤ ((Nat.ceil (((n : ℝ) - (N_a : ℝ)) / (b : ℝ)) : ℕ) : ℕ∞) := by
    rw [← hceil_eq]
    exact hcol_ub.chromaticNumber_le
  have hge : ((Nat.ceil (((n : ℝ) - (N_a : ℝ)) / (b : ℝ)) : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
    chromatic_top_packing_ceiling_lower hb G hα hpack_ub
  have hpin : G.chromaticNumber = ((Nat.ceil (((n : ℝ) - (N_a : ℝ)) / (b : ℝ)) : ℕ) : ℕ∞) :=
    le_antisymm hle hge
  have hK_eq : gbplusLinearizedRoot (n : ℝ) (b : ℝ) B_n F₀ r_eff (N_a : ℝ) j₀ k₀ μ_b N_b =
      ((n : ℝ) - (N_a : ℝ)) / (b : ℝ) := by
    unfold gbplusLinearizedRoot
    have hle0 : -(gbplusBoundaryScore F₀ r_eff (N_a : ℝ) j₀ k₀ μ_b N_b) / B_n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hBn)
    rw [max_eq_left hle0, add_zero]
  exact ⟨hpin, by rw [hK_eq, hpin]⟩

/-- **Theorem 25 (`unfolding_score_variance_covariance`).**
Exact finite-space Gaussian unfolding mean, variance, covariance, and `2 × 2` covariance-determinant
identities (`thm:gbplus-front` (b)/(d) & `cor:gbplus-unfolding`, lines 2876–2880):
for uncorrelated standardized variables `G, T` (`𝔼[G] = 𝔼[T] = 0`, `Var(G) = Var(T) = 1`,
`Cov(G, T) = 0`) on any finite probability space `μ`, `ρ ∈ [-1, 1]`, and `u ∈ ℝ`, setting
`R_std(ω) = u - ρ G(ω) + √(1 - ρ²) T(ω)`:
1. `𝔼[R_std] = u`
2. `Var(R_std) = 1` (and in particular `Var(-ρ G + √(1 - ρ²) T) = 1`)
3. `Cov(G, R_std) = -ρ`
4. `Cov(T, R_std) = √(1 - ρ²)`
5. `Var(G) * Var(R_std) - Cov(G, R_std)² = 1 - ρ²`. -/
theorem unfolding_score_variance_covariance {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (G T : Ω → ℝ) (ρ u : ℝ)
    (hρ : ρ ^ 2 ≤ 1)
    (hEG : μ.E G = 0) (hET : μ.E T = 0)
    (hVG : μ.Var G = 1) (hVT : μ.Var T = 1)
    (hCov : μ.Cov G T = 0) :
    let R_std : Ω → ℝ := fun ω => u - ρ * G ω + Real.sqrt (1 - ρ ^ 2) * T ω
    μ.E R_std = u ∧
    μ.Var R_std = 1 ∧
    μ.Cov G R_std = -ρ ∧
    μ.Cov T R_std = Real.sqrt (1 - ρ ^ 2) ∧
    μ.Var G * μ.Var R_std - μ.Cov G R_std ^ 2 = 1 - ρ ^ 2 := by
  intro R_std
  set s := Real.sqrt (1 - ρ ^ 2)
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hEG2 : μ.E (fun ω => G ω ^ 2) = 1 := by
    have h := μ.Var_eq_E_sq_sub_sq_E G; rw [hVG, hEG] at h; linarith
  have hET2 : μ.E (fun ω => T ω ^ 2) = 1 := by
    have h := μ.Var_eq_E_sq_sub_sq_E T; rw [hVT, hET] at h; linarith
  have hEGT : μ.E (fun ω => G ω * T ω) = 0 := by
    have h := μ.Cov_eq_E_mul_sub G T; rw [hCov, hEG, hET] at h; linarith
  have hER : μ.E R_std = u := by
    dsimp only [R_std]
    have h : (fun ω => u - ρ * G ω + s * T ω) =
        (fun ω => (u : ℝ) + ((-ρ) * G ω + s * T ω)) := by ext ω; ring
    change μ.E (fun ω => u - ρ * G ω + s * T ω) = u
    rw [h, μ.E_add, μ.E_const, μ.E_add, μ.E_const_mul, μ.E_const_mul, hEG, hET]
    ring
  have hVR : μ.Var R_std = 1 := by
    unfold FinProbSpace.Var
    rw [hER]
    have h : (fun ω => (R_std ω - u) ^ 2) =
        (fun ω => ρ ^ 2 * G ω ^ 2 - 2 * ρ * s * (G ω * T ω) + s ^ 2 * T ω ^ 2) := by
      ext ω; dsimp only [R_std]; ring
    rw [h, μ.E_add, μ.E_sub, μ.E_const_mul, μ.E_const_mul, μ.E_const_mul, hEG2, hEGT, hET2, hs2]
    ring
  have hCovGR : μ.Cov G R_std = -ρ := by
    unfold FinProbSpace.Cov
    rw [hEG, hER]
    have h : (fun ω => (G ω - 0) * (R_std ω - u)) =
        (fun ω => (-ρ) * G ω ^ 2 + s * (G ω * T ω)) := by
      ext ω; dsimp only [R_std]; ring
    rw [h, μ.E_add, μ.E_const_mul, μ.E_const_mul, hEG2, hEGT]
    ring
  have hCovTR : μ.Cov T R_std = s := by
    unfold FinProbSpace.Cov
    rw [hET, hER]
    have h : (fun ω => (T ω - 0) * (R_std ω - u)) =
        (fun ω => (-ρ) * (G ω * T ω) + s * T ω ^ 2) := by
      ext ω; dsimp only [R_std]; ring
    rw [h, μ.E_add, μ.E_const_mul, μ.E_const_mul, hEGT, hET2]
    ring
  refine ⟨hER, hVR, hCovGR, hCovTR, ?_⟩
  rw [hVG, hVR, hCovGR]
  ring

/-- **Theorem 26 (`unfolding_hinge_and_fixed_density_consistency`).**
Exact sign and parameterization consistency with `thm:gbplus-front` (b)/(d) and
`cor:gbplus-unfolding` (lines 459–484 & 2876–2886):
1. *Fixed density `A ∈ (1/3, 1/2)` (`ρ = 0`):* `R_std = u + T`, `Cov(G, R_std) = 0`, and the
   unfolding variable `-G` has unit variance `Var(-G) = 1` and zero covariance with `R_std`.
2. *Balanced hinge (`ρ = e^c / √(1 + e^{2c})`, `c ∈ ℝ`):* `0 < ρ < 1`,
   `√(1 - ρ²) = 1 / √(1 + e^{2c}) > 0`, `Cov(G, R_std) = -ρ < 0` (strictly negative sign matching
   the correlated half-space in `paper.tex` line 484), and the `2 × 2` covariance determinant
   `1 - ρ² = 1 / (1 + e^{2c}) > 0` (nonsingular bivariate law, `paper.tex` line 2876). -/
theorem unfolding_hinge_and_fixed_density_consistency {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (G T : Ω → ℝ) (u c : ℝ)
    (hEG : μ.E G = 0) (hET : μ.E T = 0)
    (hVG : μ.Var G = 1) (hVT : μ.Var T = 1)
    (hCov : μ.Cov G T = 0) :
    let R_fixed : Ω → ℝ := fun ω => u - 0 * G ω + Real.sqrt (1 - 0 ^ 2) * T ω
    let ρ_hinge := Real.exp c / Real.sqrt (1 + Real.exp (2 * c))
    let R_hinge : Ω → ℝ := fun ω => u - ρ_hinge * G ω + Real.sqrt (1 - ρ_hinge ^ 2) * T ω
    -- (1) Fixed-density decoupling (ρ = 0)
    ((∀ ω, R_fixed ω = u + T ω) ∧ μ.Cov G R_fixed = 0 ∧ μ.Var (fun ω => -G ω) = 1) ∧
    -- (2) Balanced-hinge strict correlation & nonsingularity (c ∈ ℝ)
    (0 < ρ_hinge ∧ ρ_hinge < 1 ∧
      Real.sqrt (1 - ρ_hinge ^ 2) = 1 / Real.sqrt (1 + Real.exp (2 * c)) ∧
      μ.Cov G R_hinge = -ρ_hinge ∧ μ.Cov G R_hinge < 0 ∧
      μ.Var G * μ.Var R_hinge - μ.Cov G R_hinge ^ 2 = 1 / (1 + Real.exp (2 * c)) ∧
      0 < μ.Var G * μ.Var R_hinge - μ.Cov G R_hinge ^ 2) := by
  intro R_fixed ρ_hinge R_hinge
  -- Part 1: ρ = 0
  have hfixed := unfolding_score_variance_covariance μ G T 0 u (by norm_num) hEG hET hVG hVT hCov
  have hRf_eq : ∀ ω, R_fixed ω = u + T ω := by
    intro ω; dsimp only [R_fixed]; norm_num
  have hVnegG : μ.Var (fun ω => -G ω) = 1 := by
    have hEneg : μ.E (fun ω => -G ω) = 0 := by
      have : (fun ω => -G ω) = (fun ω => (-1 : ℝ) * G ω) := by ext ω; ring
      rw [this, μ.E_const_mul, hEG, mul_zero]
    unfold FinProbSpace.Var
    rw [hEneg]
    have : (fun ω => (-G ω - 0) ^ 2) = (fun ω => (G ω - 0) ^ 2) := by ext ω; ring
    rw [this, ← hEG]
    exact hVG
  -- Part 2: balanced hinge ρ_hinge = exp c / √(1 + exp(2c))
  have hexp_pos : 0 < Real.exp c := Real.exp_pos c
  have hexp2_eq : Real.exp (2 * c) = Real.exp c ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hden_pos : 0 < 1 + Real.exp (2 * c) := by positivity
  have hsqrt_den_pos : 0 < Real.sqrt (1 + Real.exp (2 * c)) := Real.sqrt_pos.mpr hden_pos
  have hρ_pos : 0 < ρ_hinge := div_pos hexp_pos hsqrt_den_pos
  have hρ_sq : ρ_hinge ^ 2 = Real.exp (2 * c) / (1 + Real.exp (2 * c)) := by
    dsimp only [ρ_hinge]
    rw [div_pow, Real.sq_sqrt (le_of_lt hden_pos), hexp2_eq]
  have h1mρ2 : 1 - ρ_hinge ^ 2 = 1 / (1 + Real.exp (2 * c)) := by
    rw [hρ_sq]
    field_simp [ne_of_gt hden_pos]
    ring
  have hρ_le1 : ρ_hinge ^ 2 ≤ 1 := by
    rw [hρ_sq]
    exact (div_le_one hden_pos).mpr (by linarith)
  have hρ_lt1 : ρ_hinge < 1 := by
    have hlt : ρ_hinge ^ 2 < 1 := by
      rw [hρ_sq]
      exact (div_lt_one hden_pos).mpr (by linarith)
    nlinarith
  have hsqrt_1m : Real.sqrt (1 - ρ_hinge ^ 2) = 1 / Real.sqrt (1 + Real.exp (2 * c)) := by
    rw [h1mρ2, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hhinge := unfolding_score_variance_covariance μ G T ρ_hinge u hρ_le1 hEG hET hVG hVT hCov
  refine ⟨⟨hRf_eq, by rw [hfixed.2.2.1]; ring, hVnegG⟩,
    hρ_pos, hρ_lt1, hsqrt_1m, hhinge.2.2.1, by linarith [hhinge.2.2.1], ?_, ?_⟩
  · rw [hhinge.2.2.2.2, h1mρ2]
  · rw [hhinge.2.2.2.2, h1mρ2]
    exact div_pos one_pos hden_pos

end Paper2.BoundaryAndSteinCore
