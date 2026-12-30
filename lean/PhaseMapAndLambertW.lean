module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Module 1: Global Phase Map, Jammed Boundaries, and Lambert-W Tree-Martingale Variance

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Exact Lean 4.37.0 formalisation of the deterministic analytic foundations of Paper II
(*The Chromatic Number of Dense Random Graphs: Packing Transitions and Exact Formulas*):
1. Edge-density entropy map `H(p) = -1 / ln(1 - p)`, `A(p) = 2 H(p)`, critical density
   `p_crit = 1 - e^{-2}`, second/third landmarks `1 - e^{-4}`, `1 - e^{-6}`, and the
   saturated-phase width-exponent drop below `1/4` (Corollary `cor:v6-saturated-clt`(b)).
2. Phase functions `I(y) = y + (1 - y) ln(1 - y)`, `K_H(y) = -2 H ln(1 - y)`,
   `J_H(y) = 2 H I(y) / y`, exact composition identity, strict monotonicity, price margin
   `K_H(y) > 2 J_H(y)`, Jensen packing bound `J_{u/2}(1/(1+m)) < 1/2`, and the all-`H`
   heavy-column near-pair ratio `R_near(1/H) < 1` (Theorem `thm:v6-global-phase`).
3. Supercritical jammed boundary `m_*(A) ∈ (0, A)` solving `1 - m_* + A ln m_* = 0`,
   exact boundary identities for `t_- = 1 - m_*` and `x_-(H) = 2H - m_*`, the sharp bound
   `x_-(H) < 3/10 < 1/3`, full Lemma `lem:jam-ineq` margins, and boundary score slope
   positivity `P_* > 0` (eq. `eq:v7-PQ-exp`).
4. Lambert-W tree-martingale fixed point `w = e^{-d₀ w}`, bijection `u ↦ u e^u` on `[0, ∞)`,
   exact uniqueness threshold `d₀ ≤ e` vs. two-cycle existence for `d₀ > e`, coupled
   two-future fixed-point uniqueness, exact coupled integral identity
   `w - ∫_{w²}^{w} ln(z / w²) / (d₀ z) dz = w - (1/2) d₀ w² = v(d₀)`, variance sandwich
   `w² < v(d₀) < w` on `(0, e]`, exact sign threshold `d₀ = 2 e²`, exact derivatives,
   strict monotonicity and strict convexity of `v(d₀)` on `[0, e]`, and the intensity
   integral identity `∫₀^{d₀} w(s) ds = d₀ w(d₀) + (1/2) (d₀ w(d₀))²`.

Every theorem uses strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `admit`, zero `native_decide`, zero `unsafe`, and zero custom axioms.
-/

@[expose] public section

namespace ChiGnp.PhaseMapAndLambertW

open Real Set Filter Topology MeasureTheory intervalIntegral

/-! ## Definitions Matching Paper II (`paper.tex`) -/

/-- Edge-density entropy scale `H(p) = -1 / ln(1 - p)` (Paper II, Section 1). -/
noncomputable def phaseH (p : ℝ) : ℝ := -1 / Real.log (1 - p)

/-- Cycle-period parameter `A(p) = 2 H(p) = -2 / ln(1 - p)` (Paper II, Section 1). -/
noncomputable def phaseA (p : ℝ) : ℝ := 2 * phaseH p

/-- Critical density `p_crit = 1 - e^{-2}` where `2 H(p) = 1` (Paper II, Section 1). -/
noncomputable def pCrit : ℝ := 1 - Real.exp (-2)

/-- Second density landmark `p_{1/2} = 1 - e^{-4}` where `2 H(p) = 1/2` (Corollary 1.4(b)). -/
noncomputable def pHalf : ℝ := 1 - Real.exp (-4)

/-- Third density landmark `p_{1/3} = 1 - e^{-6}` where `2 H(p) = 1/3` (Theorem 1.13). -/
noncomputable def pThird : ℝ := 1 - Real.exp (-6)

/-- Inverse of `phaseH`: `pOfH H = 1 - e^{-1/H}` mapping `(0, ∞)` onto `(0, 1)`. -/
noncomputable def pOfH (H : ℝ) : ℝ := 1 - Real.exp (-1 / H)

/-- Phase entropy function `I(y) = y + (1 - y) ln(1 - y)` (Paper II, eq. `eq:intro-phase-fns`). -/
noncomputable def phaseI (y : ℝ) : ℝ := y + (1 - y) * Real.log (1 - y)

/-- Marginal price function `K_H(y) = -2 H ln(1 - y)` (Paper II, eq. `eq:intro-phase-fns`). -/
noncomputable def phaseK (H y : ℝ) : ℝ := -(2 * H) * Real.log (1 - y)

/-- Packing ceiling curve `J_H(y) = 2 H I(y) / y` (Paper II, eq. `eq:intro-phase-fns`). -/
noncomputable def phaseJ (H y : ℝ) : ℝ := (2 * H) * phaseI y / y

/-- Heavy-column near-pair ratio `R_near(q) = (1.226 + 5.022 q) / (8.71 (1 + q))`
    (Paper II, Theorem `thm:v6-global-phase`(c)). -/
noncomputable def nearPairRatio (q : ℝ) : ℝ :=
  (1226 / 1000 + 5022 / 1000 * q) / (871 / 100 * (1 + q))

/-- Supercritical jammed root equation `g_A(m) = 1 - m + A ln m` (Paper II, Section 2.1 Step 3). -/
noncomputable def jammedEq (A m : ℝ) : ℝ := 1 - m + A * Real.log m

/-! ## Section 1: Density Map `H(p)`, `A(p) = 2 H(p)`, and Critical Landmarks -/

/-- Exact Paper II statement (Section 1): `H(p) = -1 / ln(1 - p)` is positive and strictly
decreasing on `(0, 1)`, forming an order-reversing bijection with `(0, ∞)` whose exact
inverse is `pOfH H = 1 - e^{-1/H}`. -/
theorem phaseH_pos_strictAnti_bijection :
    (∀ p ∈ Ioo (0 : ℝ) 1, 0 < phaseH p) ∧
    StrictAntiOn phaseH (Ioo (0 : ℝ) 1) ∧
    (∀ p ∈ Ioo (0 : ℝ) 1, pOfH (phaseH p) = p) ∧
    (∀ H : ℝ, 0 < H → pOfH H ∈ Ioo (0 : ℝ) 1 ∧ phaseH (pOfH H) = H) := by
  have hlog_neg : ∀ p ∈ Ioo (0 : ℝ) 1, Real.log (1 - p) < 0 := fun p hp =>
    Real.log_neg (by linarith [hp.2]) (by linarith [hp.1])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    unfold phaseH
    exact div_pos_of_neg_of_neg (by norm_num) (hlog_neg p hp)
  · intro p₁ hp₁ p₂ hp₂ hlt
    unfold phaseH
    have hl₁ : Real.log (1 - p₁) < 0 := hlog_neg p₁ hp₁
    have hlog_lt : Real.log (1 - p₂) < Real.log (1 - p₁) :=
      Real.log_lt_log (by linarith [hp₂.2]) (by linarith)
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_neg_of_lt hl₁ hlog_lt
  · intro p hp
    have h1mp : 0 < 1 - p := by linarith [hp.2]
    have hlog_ne : Real.log (1 - p) ≠ 0 := ne_of_lt (hlog_neg p hp)
    unfold pOfH phaseH
    have harg : -1 / (-1 / Real.log (1 - p)) = Real.log (1 - p) := by
      field_simp
    rw [harg, Real.exp_log h1mp]
    ring
  · intro H hH
    have hneg : -1 / H < 0 := div_neg_of_neg_of_pos (by norm_num) hH
    have hexp_lt : Real.exp (-1 / H) < 1 := Real.exp_lt_one_iff.mpr hneg
    have hexp_pos : 0 < Real.exp (-1 / H) := Real.exp_pos _
    refine ⟨⟨by unfold pOfH; linarith, by unfold pOfH; linarith⟩, ?_⟩
    unfold phaseH pOfH
    have hsub : 1 - (1 - Real.exp (-1 / H)) = Real.exp (-1 / H) := by ring
    rw [hsub, Real.log_exp]
    field_simp

/-- Exact Paper II statement (Section 1): For `p ∈ (0, 1)`, `2 H(p) = 1 ↔ p = 1 - e^{-2}`,
with subcritical `2 H(p) > 1 ↔ p < 1 - e^{-2}` and supercritical `2 H(p) < 1 ↔ p > 1 - e^{-2}`. -/
theorem phaseA_critical_dichotomy {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (phaseA p = 1 ↔ p = pCrit) ∧
    (1 < phaseA p ↔ p < pCrit) ∧
    (phaseA p < 1 ↔ pCrit < p) := by
  have hpCrit_mem : pCrit ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · unfold pCrit
      have : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    · unfold pCrit
      linarith [Real.exp_pos (-2 : ℝ)]
  have hA_crit : phaseA pCrit = 1 := by
    unfold phaseA phaseH pCrit
    have hsub : 1 - (1 - Real.exp (-2 : ℝ)) = Real.exp (-2 : ℝ) := by ring
    rw [hsub, Real.log_exp]
    norm_num
  have hA_anti : StrictAntiOn phaseA (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    unfold phaseA
    have := phaseH_pos_strictAnti_bijection.2.1 hx hy hxy
    linarith
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      rcases lt_trichotomy p pCrit with hlt | heq | hgt
      · exfalso; linarith [hA_anti hp hpCrit_mem hlt]
      · exact heq
      · exfalso; linarith [hA_anti hpCrit_mem hp hgt]
    · intro h; rw [h, hA_crit]
  · constructor
    · intro h
      rcases lt_trichotomy p pCrit with hlt | heq | hgt
      · exact hlt
      · exfalso; rw [heq, hA_crit] at h; exact lt_irrefl _ h
      · exfalso; linarith [hA_anti hpCrit_mem hp hgt]
    · intro hlt
      rw [← hA_crit]
      exact hA_anti hp hpCrit_mem hlt
  · constructor
    · intro h
      rcases lt_trichotomy p pCrit with hlt | heq | hgt
      · exfalso; linarith [hA_anti hp hpCrit_mem hlt]
      · exfalso; rw [heq, hA_crit] at h; exact lt_irrefl _ h
      · exact hgt
    · intro hgt
      rw [← hA_crit]
      exact hA_anti hpCrit_mem hp hgt

/-- Exact Paper II statement (Corollary `cor:v6-saturated-clt`(b) & Theorem `thm:gbplus-front`):
The landmarks `pHalf = 1 - e^{-4}` and `pThird = 1 - e^{-6}` correspond exactly to
`A(p) = 1/2` and `A(p) = 1/3`, and the upper-front uniqueness interval `A(p) ∈ (1/3, 1/2)`
equals `p ∈ (1 - e^{-4}, 1 - e^{-6})`. -/
theorem phaseA_landmarks_half_and_third {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (phaseA p = 1 / 2 ↔ p = pHalf) ∧
    (phaseA p = 1 / 3 ↔ p = pThird) ∧
    (phaseA p ∈ Ioo (1 / 3 : ℝ) (1 / 2) ↔ p ∈ Ioo pHalf pThird) := by
  have hpHalf_mem : pHalf ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold pHalf; linarith [Real.exp_lt_one_iff.mpr (show (-4 : ℝ) < 0 by norm_num)],
     by unfold pHalf; linarith [Real.exp_pos (-4 : ℝ)]⟩
  have hpThird_mem : pThird ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold pThird; linarith [Real.exp_lt_one_iff.mpr (show (-6 : ℝ) < 0 by norm_num)],
     by unfold pThird; linarith [Real.exp_pos (-6 : ℝ)]⟩
  have hA_half : phaseA pHalf = 1 / 2 := by
    unfold phaseA phaseH pHalf
    have hsub : 1 - (1 - Real.exp (-4 : ℝ)) = Real.exp (-4 : ℝ) := by ring
    rw [hsub, Real.log_exp]; norm_num
  have hA_third : phaseA pThird = 1 / 3 := by
    unfold phaseA phaseH pThird
    have hsub : 1 - (1 - Real.exp (-6 : ℝ)) = Real.exp (-6 : ℝ) := by ring
    rw [hsub, Real.log_exp]; norm_num
  have hA_anti : StrictAntiOn phaseA (Ioo (0 : ℝ) 1) := fun x hx y hy hxy => by
    unfold phaseA; linarith [phaseH_pos_strictAnti_bijection.2.1 hx hy hxy]
  have hlt_iff : ∀ {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1),
      (phaseA p < phaseA q ↔ q < p) ∧ (phaseA q < phaseA p ↔ p < q) := by
    intro q hq
    refine ⟨⟨fun h => ?_, fun h => hA_anti hq hp h⟩, ⟨fun h => ?_, fun h => hA_anti hp hq h⟩⟩
    · rcases lt_trichotomy q p with h1 | h2 | h3
      · exact h1
      · rw [h2] at h; exact absurd h (lt_irrefl _)
      · exact absurd (hA_anti hp hq h3) (not_lt_of_gt h)
    · rcases lt_trichotomy p q with h1 | h2 | h3
      · exact h1
      · rw [h2] at h; exact absurd h (lt_irrefl _)
      · exact absurd (hA_anti hq hp h3) (not_lt_of_gt h)
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      rcases lt_trichotomy p pHalf with h1 | h2 | h3
      · exfalso; linarith [hA_anti hp hpHalf_mem h1]
      · exact h2
      · exfalso; linarith [hA_anti hpHalf_mem hp h3]
    · intro h; rw [h, hA_half]
  · constructor
    · intro h
      rcases lt_trichotomy p pThird with h1 | h2 | h3
      · exfalso; linarith [hA_anti hp hpThird_mem h1]
      · exact h2
      · exfalso; linarith [hA_anti hpThird_mem hp h3]
    · intro h; rw [h, hA_third]
  · constructor
    · rintro ⟨h1, h2⟩
      rw [← hA_third] at h1
      rw [← hA_half] at h2
      exact ⟨(hlt_iff hpHalf_mem).1.mp h2, (hlt_iff hpThird_mem).2.mp h1⟩
    · rintro ⟨h1, h2⟩
      rw [← hA_third, ← hA_half]
      exact ⟨(hlt_iff hpThird_mem).2.mpr h2, (hlt_iff hpHalf_mem).1.mpr h1⟩

/-- Exact Paper II statement (Corollary `cor:v6-saturated-clt`(b)): For every `p ∈ (1 - e^{-4}, 1)`,
the saturated subinterval `(2 H(p), 1/2)` is nonempty and every `x ∈ (2 H(p), 1/2)` satisfies
`x / 2 < 1 / 4 < (1 / 2) max(x, 1 - x)`. -/
theorem saturated_width_exponent_drop {p : ℝ} (hp : p ∈ Ioo pHalf 1) :
    (phaseA p < 1 / 2) ∧
    (∀ x ∈ Ioo (phaseA p) (1 / 2 : ℝ),
      x / 2 < 1 / 4 ∧ 1 / 4 < (1 / 2 : ℝ) * max x (1 - x)) := by
  have hpHalf_pos : 0 < pHalf := by
    unfold pHalf
    linarith [Real.exp_lt_one_iff.mpr (show (-4 : ℝ) < 0 by norm_num)]
  have hp_mem : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hpHalf_pos hp.1, hp.2⟩
  have hpHalf_mem : pHalf ∈ Ioo (0 : ℝ) 1 :=
    ⟨hpHalf_pos, by unfold pHalf; linarith [Real.exp_pos (-4 : ℝ)]⟩
  have hA_half : phaseA pHalf = 1 / 2 := by
    unfold phaseA phaseH pHalf
    have hsub : 1 - (1 - Real.exp (-4 : ℝ)) = Real.exp (-4 : ℝ) := by ring
    rw [hsub, Real.log_exp]; norm_num
  have hA_lt : phaseA p < 1 / 2 := by
    rw [← hA_half]
    unfold phaseA
    linarith [phaseH_pos_strictAnti_bijection.2.1 hpHalf_mem hp_mem hp.1]
  refine ⟨hA_lt, fun x hx => ?_⟩
  constructor
  · linarith [hx.2]
  · have h1 : 1 - x ≤ max x (1 - x) := le_max_right x (1 - x)
    linarith [hx.2]

/-! ## Section 2: Phase Functions `I`, `J_H`, `K_H`, Prefix Identity, and All-`H` Margins -/

private lemma log_one_sub_add_div_pos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (1 - y) + y / (1 - y) := by
  have h1my : 0 < 1 - y := by linarith [hy.2]
  have hinv : 1 < 1 / (1 - y) := by
    rw [one_lt_div h1my]; linarith [hy.1]
  have hlog := Real.log_lt_sub_one_of_pos (div_pos one_pos h1my) (ne_of_gt hinv)
  rw [Real.log_div one_ne_zero (ne_of_gt h1my), Real.log_one, zero_sub] at hlog
  have hsub : 1 / (1 - y) - 1 = y / (1 - y) := by field_simp; ring
  linarith

private lemma neg_log_one_sub_gt_self {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    y < -Real.log (1 - y) := by
  have h1my : 0 < 1 - y := by linarith [hy.2]
  have hne : 1 - y ≠ 1 := by linarith [hy.1]
  have h := Real.log_lt_sub_one_of_pos h1my hne
  linarith

private lemma hasDerivAt_const_sub_id (c y : ℝ) :
    HasDerivAt (fun t : ℝ => c - t) (-1) y := by
  simpa using (hasDerivAt_const y c).fun_sub (hasDerivAt_id' y)

private lemma hasDerivAt_log_one_sub {y : ℝ} (h1my : 1 - y ≠ 0) :
    HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - y)) y := by
  simpa [div_eq_mul_inv] using (hasDerivAt_const_sub_id 1 y).log h1my

/-- Exact Paper II statement (Section 2.1): On `(0, 1)`, `I(y) > 0`, `0 < I(y) / y < 1`,
`y ↦ I(y) / y` is strictly increasing, and hence for every `H > 0`, `J_H` is strictly
increasing on `(0, 1)` with `0 < J_H(y) < 2 H`. -/
theorem phaseI_pos_and_phaseJ_strictMono :
    (∀ y ∈ Ioo (0 : ℝ) 1, 0 < phaseI y ∧ phaseI y / y < 1) ∧
    StrictMonoOn (fun y => phaseI y / y) (Ioo (0 : ℝ) 1) ∧
    (∀ H : ℝ, 0 < H → StrictMonoOn (phaseJ H) (Ioo (0 : ℝ) 1) ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, 0 < phaseJ H y ∧ phaseJ H y < 2 * H) := by
  have hI_pos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < phaseI y := by
    intro y hy
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have h := log_one_sub_add_div_pos hy
    unfold phaseI
    have hmul := mul_pos h1my h
    have hsimp : (1 - y) * (Real.log (1 - y) + y / (1 - y)) =
        y + (1 - y) * Real.log (1 - y) := by
      field_simp; ring
    linarith
  have hI_div_lt : ∀ y ∈ Ioo (0 : ℝ) 1, phaseI y / y < 1 := by
    intro y hy
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg h1my (by linarith [hy.1])
    rw [div_lt_one hy.1]
    unfold phaseI
    nlinarith
  have hderiv_ratio : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => phaseI t / t) (-(y + Real.log (1 - y)) / y ^ 2) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy.1
    have h1my : 1 - y ≠ 0 := ne_of_gt (by linarith [hy.2])
    have hlog := hasDerivAt_log_one_sub h1my
    have h1 := hasDerivAt_const_sub_id 1 y
    have hI : HasDerivAt phaseI (-Real.log (1 - y)) y := by
      unfold phaseI
      have hsum := (hasDerivAt_id' y).fun_add (h1.fun_mul hlog)
      convert hsum using 1
      field_simp
      ring
    have hq := hI.fun_div (hasDerivAt_id' y) hy0
    convert hq using 1
    unfold phaseI
    field_simp
    ring
  have hmono_ratio : StrictMonoOn (fun y => phaseI y / y) (Ioo (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1)
    · intro y hy
      exact (hderiv_ratio y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      rw [(hderiv_ratio y hy).deriv]
      have hnum : 0 < -(y + Real.log (1 - y)) := by
        linarith [neg_log_one_sub_gt_self hy]
      exact div_pos hnum (sq_pos_of_pos hy.1)
  refine ⟨fun y hy => ⟨hI_pos y hy, hI_div_lt y hy⟩, hmono_ratio, ?_⟩
  intro H hH
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hlt := hmono_ratio hx hy hxy
    unfold phaseJ
    have h2H : 0 < 2 * H := by linarith
    calc 2 * H * phaseI x / x = (2 * H) * (phaseI x / x) := by ring
      _ < (2 * H) * (phaseI y / y) := mul_lt_mul_of_pos_left hlt h2H
      _ = 2 * H * phaseI y / y := by ring
  · intro y hy
    unfold phaseJ
    have h2H : 0 < 2 * H := by linarith
    constructor
    · exact div_pos (mul_pos h2H (hI_pos y hy)) hy.1
    · calc 2 * H * phaseI y / y = (2 * H) * (phaseI y / y) := by ring
        _ < (2 * H) * 1 := mul_lt_mul_of_pos_left (hI_div_lt y hy) h2H
        _ = 2 * H := by ring

/-- Exact Paper II statement (Section 2.1 Step 3 & Lemma `lem:jam-ineq`): For every `H > 0`,
`y ↦ K_H(y) / y` is strictly increasing on `(0, 1)`, and `K_H(y) > 2 J_H(y)` on `(0, 1)`
(equivalently `γ = K_H(y) - J_H(y) > J_H(y) > 0`). -/
theorem phaseK_div_strictMono_and_gt_two_J {H : ℝ} (hH : 0 < H) :
    StrictMonoOn (fun y => phaseK H y / y) (Ioo (0 : ℝ) 1) ∧
    (∀ y ∈ Ioo (0 : ℝ) 1, 2 * phaseJ H y < phaseK H y) := by
  have h2H : 0 < 2 * H := by linarith
  have hKdiv_mono : StrictMonoOn (fun y => phaseK H y / y) (Ioo (0 : ℝ) 1) := by
    have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t => phaseK H t / t)
          ((2 * H) * (Real.log (1 - y) + y / (1 - y)) / y ^ 2) y := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_gt hy.1
      have h1my : 1 - y ≠ 0 := ne_of_gt (by linarith [hy.2])
      have hlog := hasDerivAt_log_one_sub h1my
      have hK : HasDerivAt (phaseK H) ((2 * H) / (1 - y)) y := by
        unfold phaseK
        convert hlog.const_mul (-(2 * H)) using 1
        field_simp
      have hq := hK.fun_div (hasDerivAt_id' y) hy0
      convert hq using 1
      unfold phaseK
      field_simp
      ring
    apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1)
    · intro y hy
      exact (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      rw [(hderiv y hy).deriv]
      exact div_pos (mul_pos h2H (log_one_sub_add_div_pos hy)) (sq_pos_of_pos hy.1)
  have hK_gt_2J : ∀ y ∈ Ioo (0 : ℝ) 1, 2 * phaseJ H y < phaseK H y := by
    let f : ℝ → ℝ := fun t => -(2 - t) * Real.log (1 - t) - 2 * t
    have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt f (Real.log (1 - t) + t / (1 - t)) t := by
      intro t ht
      have h1mt : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
      have h1 : HasDerivAt (fun s : ℝ => -(2 - s)) 1 t := by
        simpa using (hasDerivAt_const_sub_id 2 t).fun_neg
      have hlog := hasDerivAt_log_one_sub h1mt
      have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have hcomb := (h1.fun_mul hlog).fun_sub h2
      convert hcomb using 1
      field_simp
      ring
    have hf_cont : ContinuousOn f (Ico (0 : ℝ) 1) := by
      intro t ht
      have h1mt : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
      have h1 : ContinuousAt (fun s : ℝ => -(2 - s)) t :=
        (continuousAt_const.sub continuousAt_id).neg
      have h2 : ContinuousAt (fun s => Real.log (1 - s)) t :=
        ContinuousAt.log (continuousAt_const.sub continuousAt_id) h1mt
      have h3 : ContinuousAt (fun s : ℝ => 2 * s) t := continuousAt_const.mul continuousAt_id
      exact ((h1.mul h2).sub h3).continuousWithinAt
    have hf_mono : StrictMonoOn f (Ico (0 : ℝ) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ico (0 : ℝ) 1) hf_cont
      intro t ht
      rw [interior_Ico] at ht
      rw [(hf_deriv t ht).deriv]
      exact log_one_sub_add_div_pos ht
    intro y hy
    have hf0 : f 0 = 0 := by simp [f]
    have hfy : 0 < f y := by
      rw [← hf0]
      exact hf_mono ⟨le_refl 0, zero_lt_one⟩ ⟨le_of_lt hy.1, hy.2⟩ hy.1
    have hident : phaseK H y - 2 * phaseJ H y = (2 * H) * f y / y := by
      unfold phaseK phaseJ phaseI
      simp only [f]
      have hy0 : y ≠ 0 := ne_of_gt hy.1
      field_simp
      ring
    linarith [div_pos (mul_pos h2H hfy) hy.1]
  exact ⟨hKdiv_mono, hK_gt_2J⟩

/-- Exact Paper II identity (Section 2.2, line 794): For all `t, z ∈ (0, 1)`,
`I(t + (1 - t) z) = I(t) + (1 - t) I(z) - (1 - t) z ln(1 - t)`. -/
theorem phaseI_composition_identity {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    phaseI (t + (1 - t) * z) =
      phaseI t + (1 - t) * phaseI z - (1 - t) * z * Real.log (1 - t) := by
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1mz : 0 < 1 - z := by linarith [hz.2]
  unfold phaseI
  have hprod : 1 - (t + (1 - t) * z) = (1 - t) * (1 - z) := by ring
  rw [hprod, Real.log_mul (ne_of_gt h1mt) (ne_of_gt h1mz)]
  ring

/-- Exact Paper II analytic bound (Theorem `thm:v6-global-phase`(a) Step 2, line 750):
For `u > 1/2` and `m = u - 1/2 > 0`, `J_{u/2}(1/(1+m)) = u (1 - m ln(1 + 1/m)) < 1/2`. -/
theorem jensen_packing_half_bound {u : ℝ} (hu : 1 / 2 < u) :
    let m := u - 1 / 2
    phaseJ (u / 2) (1 / (1 + m)) = u * (1 - m * Real.log (1 + 1 / m)) ∧
    phaseJ (u / 2) (1 / (1 + m)) < 1 / 2 := by
  intro m
  have hm : 0 < m := by simp only [m]; linarith
  have h1pm : 0 < 1 + m := by linarith
  have hident : phaseJ (u / 2) (1 / (1 + m)) = u * (1 - m * Real.log (1 + 1 / m)) := by
    unfold phaseJ phaseI
    have h1 : 1 - 1 / (1 + m) = m / (1 + m) := by field_simp; ring
    have h2 : 1 + 1 / m = (1 + m) / m := by field_simp; ring
    rw [h1, h2, Real.log_div (ne_of_gt hm) (ne_of_gt h1pm),
        Real.log_div (ne_of_gt h1pm) (ne_of_gt hm)]
    field_simp
    ring
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
      simpa using h.log h1pt
    have hd2 := hasDerivAt_log_one_sub h1mt
    have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    convert (hd1.fun_sub hd2).fun_sub hd3 using 1
    have hsq : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hsq]
    field_simp
    ring
  have hf_cont : ContinuousOn f (Ico (0 : ℝ) 1) := by
    intro t ht
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have hc1 : ContinuousAt (fun s => Real.log (1 + s)) t :=
      ContinuousAt.log (continuousAt_const.add continuousAt_id) h1pt
    have hc2 : ContinuousAt (fun s => Real.log (1 - s)) t :=
      ContinuousAt.log (continuousAt_const.sub continuousAt_id) h1mt
    have hc3 : ContinuousAt (fun s : ℝ => 2 * s) t := continuousAt_const.mul continuousAt_id
    exact ((hc1.sub hc2).sub hc3).continuousWithinAt
  have hf_mono : StrictMonoOn f (Ico (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico (0 : ℝ) 1) hf_cont
    intro t ht
    rw [interior_Ico] at ht
    rw [(hf_deriv t ht).deriv]
    exact div_pos (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2])
  set t0 : ℝ := 1 / (2 * m + 1)
  have ht0_mem : t0 ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos one_pos (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hft0 : 0 < f t0 := by
    rw [← hf0]
    exact hf_mono ⟨le_refl 0, zero_lt_one⟩ ⟨le_of_lt ht0_mem.1, ht0_mem.2⟩ ht0_mem.1
  have hlog_eq : Real.log (1 + t0) - Real.log (1 - t0) = Real.log (1 + 1 / m) := by
    have h1pt0 : 0 < 1 + t0 := by linarith [ht0_mem.1]
    have h1mt0 : 0 < 1 - t0 := by linarith [ht0_mem.2]
    rw [← Real.log_div (ne_of_gt h1pt0) (ne_of_gt h1mt0)]
    congr 1
    simp only [t0]
    field_simp
    ring
  have h2t0 : 2 * t0 = 1 / u := by
    simp only [t0, m]
    have hu0 : u ≠ 0 := by linarith
    field_simp
    ring
  have hlog_gt : 1 / u < Real.log (1 + 1 / m) := by
    simp only [f] at hft0
    linarith
  refine ⟨hident, ?_⟩
  rw [hident]
  have hmul : m * (1 / u) < m * Real.log (1 + 1 / m) := mul_lt_mul_of_pos_left hlog_gt hm
  have hbound : u * (1 - m * Real.log (1 + 1 / m)) < u * (1 - m * (1 / u)) := by
    apply mul_lt_mul_of_pos_left _ (by linarith)
    linarith
  have hsimp : u * (1 - m * (1 / u)) = 1 / 2 := by
    simp only [m]
    have hu0 : u ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Exact Paper II bound (Theorem `thm:v6-global-phase`(c), line 820): For every `H > 0`,
the single-decomposition heavy-column near-pair ratio `R_near(1/H)` is strictly less than `1`. -/
theorem allH_nearPairRatio_lt_one {H : ℝ} (hH : 0 < H) :
    nearPairRatio (1 / H) < 1 := by
  unfold nearPairRatio
  have hq : 0 < 1 / H := div_pos one_pos hH
  have hden : 0 < 871 / 100 * (1 + 1 / H) := by positivity
  rw [div_lt_one hden]
  linarith

/-! ## Section 3: Supercritical Jammed Boundary `m_*`, `x_-(H)`, Lemma `lem:jam-ineq`, and `P_*` -/

/-- Exact Paper II statement (Section 2.1 Step 3): For every `A ∈ (0, 1)`, the equation
`1 - m + A ln m = 0` has a unique solution `m_* ∈ (0, A)`, and it satisfies the sharp
asymptotic envelope `e^{-1/A} < m_* ≤ e^{1 - 1/A}`. -/
theorem existsUnique_jammedRoot {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    ∃! m, m ∈ Ioo (0 : ℝ) A ∧ jammedEq A m = 0 ∧
      Real.exp (-1 / A) < m ∧ m ≤ Real.exp (1 - 1 / A) := by
  have hderiv : ∀ m : ℝ, 0 < m → HasDerivAt (jammedEq A) (A / m - 1) m := by
    intro m hm
    unfold jammedEq
    have h1 := hasDerivAt_const_sub_id 1 m
    have h2 : HasDerivAt (fun x => A * Real.log x) (A * m⁻¹) m :=
      (Real.hasDerivAt_log (ne_of_gt hm)).const_mul A
    convert h1.fun_add h2 using 1
    ring
  have hmono : StrictMonoOn (jammedEq A) (Ioc (0 : ℝ) A) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc (0 : ℝ) A)
    · intro m hm
      exact (hderiv m hm.1).continuousAt.continuousWithinAt
    · intro m hm
      rw [interior_Ioc] at hm
      rw [(hderiv m hm.1).deriv]
      rw [sub_pos, one_lt_div hm.1]
      exact hm.2
  have hexp_pos : 0 < Real.exp (-1 / A) := Real.exp_pos _
  have hexp_lt_A : Real.exp (-1 / A) < A := by
    have h1 : 1 / A < Real.exp (1 / A) := by
      have h := Real.add_one_lt_exp (ne_of_gt (div_pos one_pos hA0))
      linarith
    have hmul : Real.exp (-1 / A) * Real.exp (1 / A) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h2 : Real.exp (-1 / A) * (1 / A) < Real.exp (-1 / A) * Real.exp (1 / A) :=
      mul_lt_mul_of_pos_left h1 hexp_pos
    rw [hmul] at h2
    have : Real.exp (-1 / A) / A < 1 := by simpa [div_eq_mul_inv] using h2
    rwa [div_lt_one hA0] at this
  have hg_low : jammedEq A (Real.exp (-1 / A)) < 0 := by
    unfold jammedEq
    rw [Real.log_exp]
    have hcancel : A * (-1 / A) = -1 := by field_simp
    linarith
  have hg_A : 0 < jammedEq A A := by
    unfold jammedEq
    have hinv : 1 / A ≠ 1 := ne_of_gt (by rw [one_lt_div hA0]; exact hA1)
    have hlog := Real.log_lt_sub_one_of_pos (div_pos one_pos hA0) hinv
    rw [Real.log_div one_ne_zero (ne_of_gt hA0), Real.log_one, zero_sub] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hA0
    have hsimp : A * (1 / A - 1) = 1 - A := by field_simp
    linarith
  have hcont : ContinuousOn (jammedEq A) (Icc (Real.exp (-1 / A)) A) := fun m hm =>
    (hderiv m (lt_of_lt_of_le hexp_pos hm.1)).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (jammedEq A (Real.exp (-1 / A))) (jammedEq A A) :=
    ⟨le_of_lt hg_low, le_of_lt hg_A⟩
  obtain ⟨m, hm_icc, hm_eq⟩ := intermediate_value_Icc (le_of_lt hexp_lt_A) hcont hmem
  have hm_gt : Real.exp (-1 / A) < m := by
    rcases lt_or_eq_of_le hm_icc.1 with h | h
    · exact h
    · exfalso; rw [← h] at hm_eq; linarith
  have hm_lt : m < A := by
    rcases lt_or_eq_of_le hm_icc.2 with h | h
    · exact h
    · exfalso; rw [h] at hm_eq; linarith
  have hm_pos : 0 < m := lt_trans hexp_pos hm_gt
  have hm_le_upper : m ≤ Real.exp (1 - 1 / A) := by
    have hlogm : Real.log m = (m - 1) / A := by
      unfold jammedEq at hm_eq
      have hA_ne : A ≠ 0 := ne_of_gt hA0
      field_simp
      linarith
    have hle : Real.log m ≤ 1 - 1 / A := by
      rw [hlogm]
      have hdiv : (m - 1) / A = m / A - 1 / A := by ring
      rw [hdiv]
      have : m / A < 1 := (div_lt_one hA0).mpr hm_lt
      linarith
    rw [← Real.exp_log hm_pos]
    exact Real.exp_le_exp.mpr hle
  refine ⟨m, ⟨⟨hm_pos, hm_lt⟩, hm_eq, hm_gt, hm_le_upper⟩, ?_⟩
  rintro m' ⟨hm'_mem, hm'_eq, -, -⟩
  rcases lt_trichotomy m' m with hlt | heq | hgt
  · exfalso
    have := hmono ⟨hm'_mem.1, le_of_lt hm'_mem.2⟩ ⟨hm_pos, le_of_lt hm_lt⟩ hlt
    linarith
  · exact heq
  · exfalso
    have := hmono ⟨hm_pos, le_of_lt hm_lt⟩ ⟨hm'_mem.1, le_of_lt hm'_mem.2⟩ hgt
    linarith

/-- Unique jammed root `m_*(A) ∈ (0, A)` of `1 - m + A ln m = 0` for `A ∈ (0, 1)`. -/
noncomputable def jammedRoot (A : ℝ) : ℝ :=
  if h : 0 < A ∧ A < 1 then
    Classical.choose (existsUnique_jammedRoot h.1 h.2).exists
  else 0

/-- Jammed packing threshold `t_-(H) = 1 - m_*(2 H)`. -/
noncomputable def tMinus (H : ℝ) : ℝ := 1 - jammedRoot (2 * H)

/-- Jammed phase boundary `x_-(H) = 2 H - m_*(2 H)` for `0 < H < 1/2`, and `0` otherwise. -/
noncomputable def xMinus (H : ℝ) : ℝ :=
  if 0 < H ∧ H < 1 / 2 then 2 * H - jammedRoot (2 * H) else 0

/-- Boundary score slope `P_*(H) = (2 H t_-(H)) / ((1 - t_-(H))(1 - 2 H)) - 1`
    (Paper II, eq. `eq:v7-PQ-exp`). -/
noncomputable def scoreSlope (H : ℝ) : ℝ :=
  (2 * H * tMinus H) / ((1 - tMinus H) * (1 - 2 * H)) - 1

private lemma jammedRoot_spec {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    jammedRoot A ∈ Ioo (0 : ℝ) A ∧ jammedEq A (jammedRoot A) = 0 ∧
      Real.exp (-1 / A) < jammedRoot A ∧ jammedRoot A ≤ Real.exp (1 - 1 / A) := by
  simp only [jammedRoot, hA0, hA1, and_self, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_jammedRoot hA0 hA1).exists

/-- Exact Paper II boundary identities (Section 2.1 Step 3 & Section 6): For `H ∈ (0, 1/2)`
(`A = 2 H ∈ (0, 1)`), `t_-(H) ∈ (1 - 2 H, 1)`, `K_H(t_-(H)) = t_-(H) = 1 - 2 H + x_-(H)`,
and `J_H(t_-(H)) = x_-(H)`. -/
theorem xMinus_boundary_identities {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    tMinus H ∈ Ioo (1 - 2 * H) 1 ∧
    phaseK H (tMinus H) = tMinus H ∧
    tMinus H = 1 - 2 * H + xMinus H ∧
    phaseJ H (tMinus H) = xMinus H := by
  have hA0 : 0 < 2 * H := by linarith
  have hA1 : 2 * H < 1 := by linarith
  have hspec := jammedRoot_spec hA0 hA1
  set m := jammedRoot (2 * H)
  have hm0 : 0 < m := hspec.1.1
  have hmA : m < 2 * H := hspec.1.2
  have heq : 1 - m + (2 * H) * Real.log m = 0 := hspec.2.1
  have hx : xMinus H = 2 * H - m := by
    simp only [xMinus, hH0, hH1, and_self, ↓reduceIte, m]
  have ht : tMinus H = 1 - m := rfl
  have ht_pos : 0 < 1 - m := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · unfold phaseK
    rw [ht]
    have hsub : 1 - (1 - m) = m := by ring
    rw [hsub]
    linarith
  · rw [ht, hx]; ring
  · unfold phaseJ phaseI
    rw [ht, hx]
    have hsub : 1 - (1 - m) = m := by ring
    rw [hsub]
    have h1mm_ne : 1 - m ≠ 0 := ne_of_gt ht_pos
    field_simp
    nlinarith

/-- Exact Paper II theorem (Theorem `thm:v6-global-phase`(a) & Lemma `lem:jam-ineq`):
For every `H ∈ (0, 1/2)` (`A = 2 H ∈ (0, 1)`), `0 < x_-(H) < min(2 H, 1 - 2 H)` and
`x_-(H) < 3/10 < 1/3`. -/
theorem xMinus_lt_three_tenths {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    0 < xMinus H ∧ xMinus H < 2 * H ∧ xMinus H < 1 - 2 * H ∧
    xMinus H < 3 / 10 ∧ xMinus H < 1 / 3 := by
  have hA0 : 0 < 2 * H := by linarith
  have hA1 : 2 * H < 1 := by linarith
  have hspec := jammedRoot_spec hA0 hA1
  set A := 2 * H
  set m := jammedRoot A
  have hm0 : 0 < m := hspec.1.1
  have hmA : m < A := hspec.1.2
  have hm1 : m < 1 := lt_trans hmA hA1
  have heq : 1 - m + A * Real.log m = 0 := hspec.2.1
  have hx_eq : xMinus H = A - m := by
    simp only [xMinus, hH0, hH1, and_self, ↓reduceIte, A, m]
  have hid := xMinus_boundary_identities hH0 hH1
  have ht_mem : tMinus H ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hid.1.1], hid.1.2⟩
  have hK_gt := (phaseK_div_strictMono_and_gt_two_J hH0).2 (tMinus H) ht_mem
  have hx_lt_1mA : xMinus H < 1 - A := by
    rw [hid.2.1, hid.2.2.2, hid.2.2.1] at hK_gt
    linarith
  have hsinh_bound : ∀ z : ℝ, 0 < z → Real.sinh z / z < (2 + Real.cosh z) / 3 := by
    let h0 : ℝ → ℝ := fun z => z * (2 + Real.cosh z) - 3 * Real.sinh z
    let h1 : ℝ → ℝ := fun z => 2 + z * Real.sinh z - 2 * Real.cosh z
    let h2 : ℝ → ℝ := fun z => z * Real.cosh z - Real.sinh z
    have hd2 : ∀ z : ℝ, HasDerivAt h2 (z * Real.sinh z) z := by
      intro z
      have ha := (hasDerivAt_id' z).fun_mul (Real.hasDerivAt_cosh z)
      convert ha.fun_sub (Real.hasDerivAt_sinh z) using 1
      ring
    have hd1 : ∀ z : ℝ, HasDerivAt h1 (h2 z) z := by
      intro z
      have ha := (hasDerivAt_const z (2 : ℝ)).fun_add
        ((hasDerivAt_id' z).fun_mul (Real.hasDerivAt_sinh z))
      have hb := (Real.hasDerivAt_cosh z).const_mul (2 : ℝ)
      convert ha.fun_sub hb using 1
      dsimp only [h2]; ring
    have hd0 : ∀ z : ℝ, HasDerivAt h0 (h1 z) z := by
      intro z
      have ha := (hasDerivAt_id' z).fun_mul
        ((hasDerivAt_const z (2 : ℝ)).fun_add (Real.hasDerivAt_cosh z))
      have hb := (Real.hasDerivAt_sinh z).const_mul (3 : ℝ)
      convert ha.fun_sub hb using 1
      dsimp only [h1]; ring
    have h2_mono : StrictMonoOn h2 (Ici (0 : ℝ)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun z _ => (hd2 z).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        rw [(hd2 z).deriv]
        exact mul_pos hz (Real.sinh_pos_iff.mpr hz)
    have h2_pos : ∀ z : ℝ, 0 < z → 0 < h2 z := fun z hz => by
      have h20 : h2 0 = 0 := by simp [h2]
      rw [← h20]; exact h2_mono (le_refl 0) (le_of_lt hz) hz
    have h1_mono : StrictMonoOn h1 (Ici (0 : ℝ)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun z _ => (hd1 z).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        rw [(hd1 z).deriv]
        exact h2_pos z hz
    have h1_pos : ∀ z : ℝ, 0 < z → 0 < h1 z := fun z hz => by
      have h10 : h1 0 = 0 := by simp [h1]
      rw [← h10]; exact h1_mono (le_refl 0) (le_of_lt hz) hz
    have h0_mono : StrictMonoOn h0 (Ici (0 : ℝ)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun z _ => (hd0 z).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        rw [(hd0 z).deriv]
        exact h1_pos z hz
    intro z hz
    have h00 : h0 0 = 0 := by simp [h0]
    have hpos : 0 < h0 z := by
      rw [← h00]; exact h0_mono (le_refl 0) (le_of_lt hz) hz
    rw [div_lt_div_iff₀ hz (by norm_num)]
    simp only [h0] at hpos
    linarith
  set z : ℝ := -(1 / 2 : ℝ) * Real.log m
  have hz : 0 < z := by
    have : Real.log m < 0 := Real.log_neg hm0 hm1
    simp only [z]; linarith
  set r : ℝ := Real.exp (-z)
  have hr_pos : 0 < r := Real.exp_pos (-z)
  have hr_sq : r ^ 2 = m := by
    simp only [r, z]
    rw [← Real.exp_natCast_mul]
    have harg : (2 : ℕ) * -(-(1 / 2 : ℝ) * Real.log m) = Real.log m := by push_cast; ring
    rw [harg, Real.exp_log hm0]
  have hA_eq : A = r * (Real.sinh z / z) := by
    have hlogm : Real.log m = -2 * z := by simp only [z]; ring
    have hA_div : A = (1 - m) / (2 * z) := by
      rw [hlogm] at heq
      have hz_ne : 2 * z ≠ 0 := by linarith
      field_simp
      linarith
    rw [hA_div, ← hr_sq]
    simp only [r, Real.sinh_eq]
    have hexp_mul : Real.exp (-z) * Real.exp z = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hexp_sq : Real.exp (-z) ^ 2 = Real.exp (-z) * Real.exp (-z) := sq _
    have hz_ne : z ≠ 0 := ne_of_gt hz
    field_simp
    nlinarith [hexp_mul, hexp_sq]
  have hrcosh : r * Real.cosh z = (1 + r ^ 2) / 2 := by
    simp only [r, Real.cosh_eq]
    have hexp_mul : Real.exp (-z) * Real.exp z = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [hexp_mul]
  have hx_lt_310 : xMinus H < 3 / 10 := by
    have hlt := mul_lt_mul_of_pos_left (hsinh_bound z hz) hr_pos
    rw [← hA_eq] at hlt
    have hquad : r * ((2 + Real.cosh z) / 3) - r ^ 2 =
        3 / 10 - (5 * r - 2) ^ 2 / 30 := by
      linarith [hrcosh, sq_nonneg (5 * r - 2)]
    have hsq_nn : 0 ≤ (5 * r - 2) ^ 2 / 30 := by positivity
    rw [hx_eq, ← hr_sq]
    linarith
  refine ⟨by linarith, by linarith, hx_lt_1mA, hx_lt_310, by linarith⟩

/-- Exact Paper II lemma (Lemma `lem:jam-ineq`, eq. `eq:jam-ineq`): For every `H ∈ (0, 1/2)`
(`A = 2 H ∈ (0, 1)`) and every `t ∈ (0, t_-(H))`, putting `x := J_H(t)` and
`γ := K_H(t) - x`, we have `0 < x < γ < 1 - 2 H` and `x < x_-(H) < 3/10 < 1/3`. -/
theorem jammed_phase_analytic_inequalities {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (ht : t ∈ Ioo (0 : ℝ) (tMinus H)) :
    let x := phaseJ H t
    let γ := phaseK H t - x
    0 < x ∧ x < γ ∧ γ < 1 - 2 * H ∧
    x < xMinus H ∧ xMinus H < 3 / 10 ∧ (3 / 10 : ℝ) < 1 / 3 := by
  intro x γ
  have hid := xMinus_boundary_identities hH0 hH1
  have hxm := xMinus_lt_three_tenths hH0 hH1
  have htMinus_mem : tMinus H ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hid.1.1], hid.1.2⟩
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hid.1.2⟩
  have hJ_prop := phaseI_pos_and_phaseJ_strictMono.2.2 H hH0
  have hK_prop := phaseK_div_strictMono_and_gt_two_J hH0
  have hx_pos : 0 < x := (hJ_prop.2 t ht_mem).1
  have hx_lt_γ : x < γ := by
    have := hK_prop.2 t ht_mem
    simp only [x, γ] at *; linarith
  have hKdiv_lt : phaseK H t / t < 1 := by
    have hlt := hK_prop.1 ht_mem htMinus_mem ht.2
    dsimp only at hlt
    rw [hid.2.1, div_self (ne_of_gt htMinus_mem.1)] at hlt
    exact hlt
  have hγ_ident : 1 + x - phaseK H t = 1 + 2 * H - phaseK H t / t := by
    simp only [x]
    unfold phaseJ phaseI phaseK
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    field_simp
    ring
  have hγ_lt : γ < 1 - 2 * H := by
    simp only [γ]
    linarith
  have hx_lt_xm : x < xMinus H := by
    rw [← hid.2.2.2]
    exact hJ_prop.1 ht_mem htMinus_mem ht.2
  exact ⟨hx_pos, hx_lt_γ, hγ_lt, hx_lt_xm, hxm.2.2.2.1, by norm_num⟩

/-- Exact Paper II identity & positivity (eq. `eq:v7-PQ-exp`, line 2342): For every
`H ∈ (0, 1/2)` (`A = 2 H ∈ (0, 1)`), the Row II boundary score slope satisfies
`P_*(H) = x_-(H) / (m_*(2 H) (1 - 2 H)) > 0`. -/
theorem jammed_score_slope_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    scoreSlope H = xMinus H / (jammedRoot (2 * H) * (1 - 2 * H)) ∧
    0 < scoreSlope H := by
  have hA0 : 0 < 2 * H := by linarith
  have hA1 : 2 * H < 1 := by linarith
  have hspec := jammedRoot_spec hA0 hA1
  have hxm := xMinus_lt_three_tenths hH0 hH1
  have hx_eq : xMinus H = 2 * H - jammedRoot (2 * H) := by
    simp only [xMinus, hH0, hH1, and_self, ↓reduceIte]
  have hm_pos : 0 < jammedRoot (2 * H) := hspec.1.1
  have h1mA_pos : 0 < 1 - 2 * H := by linarith
  have hident : scoreSlope H = xMinus H / (jammedRoot (2 * H) * (1 - 2 * H)) := by
    unfold scoreSlope tMinus
    rw [hx_eq]
    have hsub : 1 - (1 - jammedRoot (2 * H)) = jammedRoot (2 * H) := by ring
    rw [hsub]
    have hne1 : jammedRoot (2 * H) ≠ 0 := ne_of_gt hm_pos
    have hne2 : 1 - 2 * H ≠ 0 := ne_of_gt h1mA_pos
    field_simp
    ring
  refine ⟨hident, ?_⟩
  rw [hident]
  exact div_pos hxm.1 (mul_pos hm_pos h1mA_pos)

/-! ## Section 4: Lambert-W Tree-Martingale Fixed Point, Threshold `d₀ = e`, and Variance `v(d₀)` -/

/-- Exact Paper II foundation (Section 7.2): `u ↦ u e^u` is strictly increasing on `[0, ∞)`
and maps `[0, ∞)` bijectively onto `[0, ∞)` (defining the principal branch `W₀`). -/
theorem mul_exp_strictMono_bijection_nonneg :
    StrictMonoOn (fun u : ℝ => u * Real.exp u) (Ici (0 : ℝ)) ∧
    (∀ d : ℝ, 0 ≤ d → ∃! u, 0 ≤ u ∧ u * Real.exp u = d) := by
  have hmono : StrictMonoOn (fun u : ℝ => u * Real.exp u) (Ici (0 : ℝ)) := by
    intro u hu v hv huv
    have hexp_lt : Real.exp u < Real.exp v := Real.exp_lt_exp.mpr huv
    have hexp_pos : 0 < Real.exp v := Real.exp_pos v
    have h1 : u * Real.exp u ≤ u * Real.exp v :=
      mul_le_mul_of_nonneg_left (le_of_lt hexp_lt) hu
    have h2 : u * Real.exp v < v * Real.exp v := mul_lt_mul_of_pos_right huv hexp_pos
    exact lt_of_le_of_lt h1 h2
  refine ⟨hmono, fun d hd => ?_⟩
  have hcont : ContinuousOn (fun u : ℝ => u * Real.exp u) (Icc (0 : ℝ) d) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have h0 : (0 : ℝ) * Real.exp 0 = 0 := by simp
  have hd_le : d ≤ d * Real.exp d := by
    have h1 : (1 : ℝ) ≤ Real.exp d := Real.one_le_exp hd
    nlinarith
  obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc hd hcont ⟨by linarith, hd_le⟩
  refine ⟨u, ⟨hu_icc.1, hu_eq⟩, ?_⟩
  rintro u' ⟨hu'_nn, hu'_eq⟩
  rcases lt_trichotomy u' u with hlt | heq | hgt
  · exfalso; linarith [hmono hu'_nn hu_icc.1 hlt]
  · exact heq
  · exfalso; linarith [hmono hu_icc.1 hu'_nn hgt]

/-- Exact Paper II statement (Section 1.1 & Section 7.2): For every `d₀ ≥ 0`, there is a unique
`w ∈ (0, 1]` satisfying the Lambert-W fixed-point equation `w = e^{-d₀ w}`. For `d₀ > 0`,
`w > 0` solves `w = e^{-d₀ w}` if and only if `(d₀ w) e^{d₀ w} = d₀`. -/
theorem existsUnique_lambertFixedPoint {d0 : ℝ} (hd0 : 0 ≤ d0) :
    (∃! w : ℝ, w ∈ Ioc (0 : ℝ) 1 ∧ w = Real.exp (-d0 * w)) ∧
    (0 < d0 → ∀ w : ℝ, 0 < w →
      (w = Real.exp (-d0 * w) ↔ (d0 * w) * Real.exp (d0 * w) = d0)) := by
  let g : ℝ → ℝ := fun w => w - Real.exp (-d0 * w)
  have hg_mono : StrictMono g := by
    intro w₁ w₂ hlt
    simp only [g]
    have hle : Real.exp (-d0 * w₂) ≤ Real.exp (-d0 * w₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (continuous_id.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hg0 : g 0 = -1 := by simp [g]
  have hg1 : 0 ≤ g 1 := by
    simp only [g]
    have : Real.exp (-d0 * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨w, hw_icc, hw_eq⟩ :=
    intermediate_value_Icc zero_le_one hg_cont ⟨by linarith, hg1⟩
  have hw_eq' : w = Real.exp (-d0 * w) := by simp only [g] at hw_eq; linarith
  have hw_pos : 0 < w := by rw [hw_eq']; exact Real.exp_pos _
  refine ⟨⟨w, ⟨⟨hw_pos, hw_icc.2⟩, hw_eq'⟩, ?_⟩, ?_⟩
  · rintro w' ⟨_, hw'_eq⟩
    have hgw' : g w' = 0 := by simp only [g]; linarith
    rcases lt_trichotomy w' w with hlt | heq | hgt
    · exfalso; linarith [hg_mono hlt]
    · exact heq
    · exfalso; linarith [hg_mono hgt]
  · intro hd_pos y hy
    constructor
    · intro h
      have hexp : Real.exp (-d0 * y) * Real.exp (d0 * y) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc (d0 * y) * Real.exp (d0 * y)
          = d0 * (Real.exp (-d0 * y) * Real.exp (d0 * y)) := by rw [← h]; ring
        _ = d0 := by rw [hexp, mul_one]
    · intro h
      have hpos : 0 < Real.exp (d0 * y) := Real.exp_pos _
      have hexp : Real.exp (-d0 * y) * Real.exp (d0 * y) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hmul : y * Real.exp (d0 * y) = 1 := by
        have hd_ne : d0 ≠ 0 := ne_of_gt hd_pos
        nlinarith
      calc y = y * (Real.exp (d0 * y) * Real.exp (-d0 * y)) := by
              rw [mul_comm (Real.exp (d0 * y)), hexp, mul_one]
        _ = (y * Real.exp (d0 * y)) * Real.exp (-d0 * y) := by ring
        _ = Real.exp (-d0 * y) := by rw [hmul, one_mul]

/-- Unique Lambert-W fixed point `w(d₀) ∈ (0, 1]` solving `w = e^{-d₀ w}` for `d₀ ≥ 0`. -/
noncomputable def lambertWRoot (d0 : ℝ) : ℝ :=
  if h : 0 ≤ d0 then
    Classical.choose (existsUnique_lambertFixedPoint h).1.exists
  else 0

/-- Lambert-W tree-martingale variance factor `v(d₀) = w(d₀) - (1/2) d₀ w(d₀)²`
    (Paper II, Abstract & Theorem `thm:v7-bounded-D`). -/
noncomputable def treeVar (d0 : ℝ) : ℝ :=
  lambertWRoot d0 - (1 / 2 : ℝ) * d0 * (lambertWRoot d0) ^ 2

private lemma lambertWRoot_spec {d0 : ℝ} (hd0 : 0 ≤ d0) :
    lambertWRoot d0 ∈ Ioc (0 : ℝ) 1 ∧ lambertWRoot d0 = Real.exp (-d0 * lambertWRoot d0) := by
  simp only [lambertWRoot, hd0, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_lambertFixedPoint hd0).1.exists

private lemma lambertWRoot_eq_of_eq {d0 w : ℝ} (hd0 : 0 ≤ d0)
    (hw : w ∈ Ioc (0 : ℝ) 1) (heq : w = Real.exp (-d0 * w)) :
    lambertWRoot d0 = w := by
  have hu := (existsUnique_lambertFixedPoint hd0).1
  have h1 := lambertWRoot_spec hd0
  exact hu.unique h1 ⟨hw, heq⟩

/-- Exact Paper II properties of `w(d₀)`: `w(0) = 1`, `w(e) = e^{-1}`, `w` is strictly
decreasing on `[0, ∞)`, `d₀ ↦ d₀ w(d₀)` is strictly increasing on `[0, ∞)`, and the
uniqueness threshold satisfies `d₀ ≤ e ↔ d₀ w(d₀) ≤ 1 ↔ e^{-1} ≤ w(d₀)`. -/
theorem lambertWRoot_mono_and_threshold :
    lambertWRoot 0 = 1 ∧
    lambertWRoot (Real.exp 1) = Real.exp (-1) ∧
    StrictAntiOn lambertWRoot (Ici (0 : ℝ)) ∧
    StrictMonoOn (fun d0 => d0 * lambertWRoot d0) (Ici (0 : ℝ)) ∧
    (∀ d0 : ℝ, 0 ≤ d0 →
      (d0 ≤ Real.exp 1 ↔ d0 * lambertWRoot d0 ≤ 1) ∧
      (d0 ≤ Real.exp 1 ↔ Real.exp (-1) ≤ lambertWRoot d0)) := by
  have hw0 : lambertWRoot 0 = 1 :=
    lambertWRoot_eq_of_eq (le_refl 0) ⟨zero_lt_one, le_refl 1⟩ (by simp)
  have hwe : lambertWRoot (Real.exp 1) = Real.exp (-1) := by
    apply lambertWRoot_eq_of_eq (le_of_lt (Real.exp_pos 1))
    · exact ⟨Real.exp_pos (-1), Real.exp_le_one_iff.mpr (by norm_num)⟩
    · have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add]; norm_num
      have harg : -Real.exp 1 * Real.exp (-1) = -1 := by linarith
      rw [harg]
  have hanti : StrictAntiOn lambertWRoot (Ici (0 : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂ hlt
    have hs₁ := lambertWRoot_spec hd₁
    have hs₂ := lambertWRoot_spec hd₂
    by_contra hnot
    push Not at hnot
    have hd₁_nn : (0 : ℝ) ≤ d₁ := hd₁
    have hw₁_pos : 0 < lambertWRoot d₁ := hs₁.1.1
    have hw₂_pos : 0 < lambertWRoot d₂ := hs₂.1.1
    have hexp_lt : -d₂ * lambertWRoot d₂ < -d₁ * lambertWRoot d₁ := by
      nlinarith
    have hw_lt : lambertWRoot d₂ < lambertWRoot d₁ := by
      rw [hs₂.2, hs₁.2]
      exact Real.exp_lt_exp.mpr hexp_lt
    linarith
  have hprod_mono : StrictMonoOn (fun d0 => d0 * lambertWRoot d0) (Ici (0 : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂ hlt
    have hs₁ := lambertWRoot_spec hd₁
    have hs₂ := lambertWRoot_spec hd₂
    have hw_lt : lambertWRoot d₂ < lambertWRoot d₁ := hanti hd₁ hd₂ hlt
    have hlog_lt : Real.log (lambertWRoot d₂) < Real.log (lambertWRoot d₁) :=
      Real.log_lt_log hs₂.1.1 hw_lt
    rw [hs₁.2, hs₂.2, Real.log_exp, Real.log_exp] at hlog_lt
    linarith
  refine ⟨hw0, hwe, hanti, hprod_mono, fun d0 hd0 => ?_⟩
  have he_nn : (0 : ℝ) ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  have he_prod : Real.exp 1 * lambertWRoot (Real.exp 1) = 1 := by
    rw [hwe, ← Real.exp_add]; norm_num
  constructor
  · have h := hprod_mono.le_iff_le hd0 he_nn
    rw [he_prod] at h
    exact h.symm
  · have h := hanti.le_iff_ge he_nn hd0
    rw [hwe] at h
    exact h.symm

private lemma sinh_gt_self {s : ℝ} (hs : 0 < s) : s < Real.sinh s := by
  let f : ℝ → ℝ := fun t => Real.sinh t - t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.cosh t - 1) t := fun t =>
    (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)
  have hmono : StrictMonoOn f (Ici (0 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have hgt : 1 < Real.cosh t := by
        rw [Real.cosh_eq]
        have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
        have hne : Real.exp t ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr ht)
        have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        have hpos : 0 < Real.exp t := Real.exp_pos t
        nlinarith [he, hsq]
      linarith
  have hf0 : f 0 = 0 := by simp [f]
  have := hmono (le_refl 0) (le_of_lt hs) hs
  simp only [f] at this
  linarith

private lemma sinh_lt_mul_cosh {s : ℝ} (hs : 0 < s) : Real.sinh s < s * Real.cosh s := by
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := by
    intro t
    convert ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub (Real.hasDerivAt_sinh t)
      using 1
    ring
  have hmono : StrictMonoOn f (Ici (0 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hf0 : f 0 = 0 := by simp [f]
  have := hmono (le_refl 0) (le_of_lt hs) hs
  simp only [f] at this
  linarith

private noncomputable def twoCyclePhi (s : ℝ) : ℝ :=
  Real.log (s / Real.sinh s) + s * Real.cosh s / Real.sinh s

private lemma twoCyclePhi_strictMono_and_tendsto :
    StrictMonoOn twoCyclePhi (Ioi (0 : ℝ)) ∧
    Tendsto twoCyclePhi (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    (∀ s : ℝ, 0 < s → 1 < twoCyclePhi s) := by
  have hderiv : ∀ s : ℝ, 0 < s →
      HasDerivAt twoCyclePhi ((Real.sinh s ^ 2 - s ^ 2) / (s * Real.sinh s ^ 2)) s := by
    intro s hs
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt hsh_pos
    have hq_pos : 0 < s / Real.sinh s := div_pos hs hsh_pos
    have h1 : HasDerivAt (fun t => t / Real.sinh t)
        ((1 * Real.sinh s - s * Real.cosh s) / Real.sinh s ^ 2) s :=
      (hasDerivAt_id' s).fun_div (Real.hasDerivAt_sinh s) hsh_ne
    have hlog := h1.log (ne_of_gt hq_pos)
    have h2 : HasDerivAt (fun t => t * Real.cosh t / Real.sinh t)
        (((1 * Real.cosh s + s * Real.sinh s) * Real.sinh s -
          s * Real.cosh s * Real.cosh s) / Real.sinh s ^ 2) s :=
      ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).fun_div (Real.hasDerivAt_sinh s) hsh_ne
    unfold twoCyclePhi
    have hsum := hlog.fun_add h2
    convert hsum using 1
    have hpyth : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
    field_simp
    nlinarith [hpyth]
  have hmono : StrictMonoOn twoCyclePhi (Ioi (0 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      rw [(hderiv s hs).deriv]
      have hgt := sinh_gt_self hs
      have hsh_pos : 0 < Real.sinh s := lt_trans hs hgt
      have hs_pos : 0 < s := hs
      exact div_pos (by nlinarith) (mul_pos hs_pos (sq_pos_of_pos hsh_pos))
  have htend_cosh : Tendsto Real.cosh (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : ContinuousAt Real.cosh 0 := Real.continuous_cosh.continuousAt
    rw [← Real.cosh_zero]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  have htend_inv_cosh : Tendsto (fun s => 1 / Real.cosh s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Tendsto (fun s => (1 : ℝ) / Real.cosh s) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) / 1)) :=
      tendsto_const_nhds.div htend_cosh one_ne_zero
    rwa [div_one] at h
  have htend_ratio : Tendsto (fun s => s / Real.sinh s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_inv_cosh tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
      have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
      rw [div_le_div_iff₀ hch_pos hsh_pos]
      linarith [sinh_lt_mul_cosh hs]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
      rw [div_le_one hsh_pos]
      exact le_of_lt (sinh_gt_self hs)
  have htend_log : Tendsto (fun s => Real.log (s / Real.sinh s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp htend_ratio
    rw [Real.log_one] at h
    exact h
  have htend_coth : Tendsto (fun s => s * Real.cosh s / Real.sinh s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_cosh ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
      rw [le_div_iff₀ hsh_pos, one_mul]
      exact le_of_lt (sinh_lt_mul_cosh hs)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
      have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
      rw [div_le_iff₀ hsh_pos, mul_comm (Real.cosh s)]
      exact mul_le_mul_of_nonneg_right (le_of_lt (sinh_gt_self hs)) (le_of_lt hch_pos)
  have htend : Tendsto twoCyclePhi (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := htend_log.add htend_coth
    rw [zero_add] at h
    exact h
  have hgt_one : ∀ s : ℝ, 0 < s → 1 < twoCyclePhi s := by
    intro s hs
    have hs2 : 0 < s / 2 := by linarith
    have hlt : twoCyclePhi (s / 2) < twoCyclePhi s := hmono hs2 hs (by linarith)
    have hle : 1 ≤ twoCyclePhi (s / 2) := by
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hs2] with t ht
      exact le_of_lt (hmono ht.1 hs2 ht.2)
    linarith
  exact ⟨hmono, htend, hgt_one⟩

private lemma twoCycle_threshold_gt_exp {d0 u v : ℝ} (hd0 : 0 < d0)
    (hu : 0 < u) (huv : u < v)
    (h1 : Real.exp (-d0 * u) = v) (h2 : Real.exp (-d0 * v) = u) :
    Real.exp 1 < d0 := by
  have hv : 0 < v := lt_trans hu huv
  set s : ℝ := (1 / 2 : ℝ) * Real.log (v / u)
  have hs : 0 < s := by
    simp only [s]
    have hgt : 1 < v / u := (one_lt_div hu).mpr huv
    exact mul_pos (by norm_num) (Real.log_pos hgt)
  have hexp2s : Real.exp (2 * s) = v / u := by
    simp only [s]
    have harg : 2 * ((1 / 2 : ℝ) * Real.log (v / u)) = Real.log (v / u) := by ring
    rw [harg, Real.exp_log (div_pos hv hu)]
  have hdiff : d0 * (v - u) = 2 * s := by
    have hlnv : Real.log v = -d0 * u := by rw [← h1, Real.log_exp]
    have hlnu : Real.log u = -d0 * v := by rw [← h2, Real.log_exp]
    have : Real.log (v / u) = Real.log v - Real.log u :=
      Real.log_div (ne_of_gt hv) (ne_of_gt hu)
    simp only [s]
    linarith
  have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hdu : d0 * u = s * Real.exp (-s) / Real.sinh s := by
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt hsh_pos
    have hvu : v = u * Real.exp (2 * s) := by field_simp at hexp2s; linarith
    have hexp_split : Real.exp (2 * s) - 1 = 2 * Real.exp s * Real.sinh s := by
      rw [Real.sinh_eq]
      have h1' : Real.exp s * Real.exp s = Real.exp (2 * s) := by
        rw [← Real.exp_add]; ring_nf
      have h2' : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hprod : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h3 : d0 * u * (2 * Real.exp s * Real.sinh s) = 2 * s := by
      have : d0 * u * (Real.exp (2 * s) - 1) = 2 * s := by nlinarith [hvu, hdiff]
      rwa [hexp_split] at this
    have h4 : d0 * u * Real.sinh s = s * Real.exp (-s) := by
      have hm := congrArg (fun x => x * Real.exp (-s)) h3
      have hl : d0 * u * (2 * Real.exp s * Real.sinh s) * Real.exp (-s) =
          2 * (d0 * u * Real.sinh s) * (Real.exp s * Real.exp (-s)) := by ring
      rw [hl, hprod, mul_one] at hm
      linarith
    rw [eq_div_iff hsh_ne]
    exact h4
  have hdv : d0 * v = s * Real.exp s / Real.sinh s := by
    have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt hsh_pos
    have hdiff_exp : Real.exp s - Real.exp (-s) = 2 * Real.sinh s := by
      rw [Real.sinh_eq]; ring
    have : d0 * v = d0 * u + 2 * s := by linarith
    rw [this, hdu]
    field_simp
    nlinarith [hdiff_exp]
  have hlogd0 : Real.log d0 = twoCyclePhi s := by
    have hlnv : Real.log v = -d0 * u := by rw [← h1, Real.log_exp]
    have h1' : Real.log (d0 * v) = Real.log d0 + Real.log v :=
      Real.log_mul (ne_of_gt hd0) (ne_of_gt hv)
    have h2' : Real.log (d0 * v) = Real.log (s / Real.sinh s) + s := by
      rw [hdv]
      have hrew : s * Real.exp s / Real.sinh s = (s / Real.sinh s) * Real.exp s := by ring
      rw [hrew, Real.log_mul (ne_of_gt (div_pos hs hsh_pos)) (ne_of_gt (Real.exp_pos s)),
          Real.log_exp]
    have h3' : s + d0 * u = s * Real.cosh s / Real.sinh s := by
      rw [hdu]
      have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt hsh_pos
      have hsum : Real.sinh s + Real.exp (-s) = Real.cosh s := by
        rw [Real.sinh_eq, Real.cosh_eq]; ring
      field_simp
      nlinarith [hsum]
    unfold twoCyclePhi
    linarith
  have hgt1 : 1 < Real.log d0 := by
    rw [hlogd0]
    exact twoCyclePhi_strictMono_and_tendsto.2.2 s hs
  rw [← Real.exp_log hd0]
  exact Real.exp_lt_exp.mpr hgt1

private lemma twoCycle_exists_gt_exp {d0 : ℝ} (hd0 : Real.exp 1 < d0) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ Real.exp (-d0 * u) = v ∧ Real.exp (-d0 * v) = u := by
  have hd0_pos : 0 < d0 := lt_trans (Real.exp_pos 1) hd0
  have hlogd0_gt : 1 < Real.log d0 := by
    have := Real.log_lt_log (Real.exp_pos 1) hd0
    rwa [Real.log_exp] at this
  have hphi_props := twoCyclePhi_strictMono_and_tendsto
  have hphi_gt_log : ∀ s : ℝ, 0 < s → Real.log (2 * s) < twoCyclePhi s := by
    intro s hs
    have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hsh_lt : Real.sinh s < Real.exp s / 2 := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-s)]
    have hratio_gt : 2 * s / Real.exp s < s / Real.sinh s := by
      rw [div_lt_div_iff₀ (Real.exp_pos s) hsh_pos]
      nlinarith
    have hlog_gt : Real.log (2 * s) - s < Real.log (s / Real.sinh s) := by
      have h1 := Real.log_lt_log (div_pos (by linarith) (Real.exp_pos s)) hratio_gt
      rwa [Real.log_div (by linarith) (ne_of_gt (Real.exp_pos s)), Real.log_exp] at h1
    have hcoth_gt : s < s * Real.cosh s / Real.sinh s := by
      rw [lt_div_iff₀ hsh_pos]
      have hlt : Real.sinh s < Real.cosh s := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-s)]
      nlinarith
    unfold twoCyclePhi
    linarith
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), twoCyclePhi s < Real.log d0 :=
    hphi_props.2.1.eventually (gt_mem_nhds hlogd0_gt)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hev
  set s₁ : ℝ := min (δ / 2) (d0 / 2)
  have hs₁_pos : 0 < s₁ := lt_min (by linarith) (by linarith)
  have hs₁_lt_d0 : s₁ < d0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hphi_s₁ : twoCyclePhi s₁ < Real.log d0 := by
    apply hδ_sub
    refine ⟨?_, hs₁_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hphi_d0 : Real.log d0 < twoCyclePhi d0 := by
    have h1 : Real.log d0 < Real.log (2 * d0) :=
      Real.log_lt_log hd0_pos (by linarith)
    exact lt_trans h1 (hphi_gt_log d0 hd0_pos)
  have hcont : ContinuousOn twoCyclePhi (Icc s₁ d0) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs.1
    have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hs_pos)
    have hq_ne : s / Real.sinh s ≠ 0 := ne_of_gt (div_pos hs_pos (Real.sinh_pos_iff.mpr hs_pos))
    have hc1 : ContinuousAt (fun t => Real.log (t / Real.sinh t)) s :=
      ContinuousAt.log (continuousAt_id.div Real.continuous_sinh.continuousAt hsh_ne) hq_ne
    have hc2 : ContinuousAt (fun t => t * Real.cosh t / Real.sinh t) s :=
      (continuousAt_id.mul Real.continuous_cosh.continuousAt).div
        Real.continuous_sinh.continuousAt hsh_ne
    exact (hc1.add hc2).continuousWithinAt
  obtain ⟨s, hs_icc, hs_eq⟩ :=
    intermediate_value_Icc (le_of_lt hs₁_lt_d0) hcont ⟨le_of_lt hphi_s₁, le_of_lt hphi_d0⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs_icc.1
  have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs_pos
  have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt hsh_pos
  set u : ℝ := s * Real.exp (-s) / (d0 * Real.sinh s)
  set v : ℝ := s * Real.exp s / (d0 * Real.sinh s)
  have hu_pos : 0 < u := div_pos (mul_pos hs_pos (Real.exp_pos (-s))) (mul_pos hd0_pos hsh_pos)
  have hv_pos : 0 < v := div_pos (mul_pos hs_pos (Real.exp_pos s)) (mul_pos hd0_pos hsh_pos)
  have huv : u < v := by
    apply div_lt_div_of_pos_right _ (mul_pos hd0_pos hsh_pos)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hs_pos
  have hd0_ne : d0 ≠ 0 := ne_of_gt hd0_pos
  have hdu : d0 * u = s * Real.exp (-s) / Real.sinh s := by
    simp only [u]; field_simp
  have hdv : d0 * v = s * Real.exp s / Real.sinh s := by
    simp only [v]; field_simp
  have hlnv : Real.log v = -d0 * u := by
    have hv_eq : v = (s / Real.sinh s) * Real.exp s / d0 := by simp only [v]; ring
    rw [hv_eq, Real.log_div (ne_of_gt (mul_pos (div_pos hs_pos hsh_pos) (Real.exp_pos s))) hd0_ne,
        Real.log_mul (ne_of_gt (div_pos hs_pos hsh_pos)) (ne_of_gt (Real.exp_pos s)),
        Real.log_exp, ← hs_eq]
    unfold twoCyclePhi
    have hndu : -d0 * u = -(d0 * u) := by ring
    rw [hndu, hdu]
    have hsum : Real.sinh s + Real.exp (-s) = Real.cosh s := by
      rw [Real.sinh_eq, Real.cosh_eq]; ring
    field_simp
    nlinarith [hsum]
  have hlnu : Real.log u = -d0 * v := by
    have huv_ratio : u = v * Real.exp (-2 * s) := by
      simp only [u, v]
      have hexp : Real.exp s * Real.exp (-2 * s) = Real.exp (-s) := by
        rw [← Real.exp_add]; ring_nf
      rw [← hexp]
      ring
    rw [huv_ratio, Real.log_mul (ne_of_gt hv_pos) (ne_of_gt (Real.exp_pos (-2 * s))),
        Real.log_exp, hlnv]
    have hndu : -d0 * u = -(d0 * u) := by ring
    have hndv : -d0 * v = -(d0 * v) := by ring
    rw [hndu, hndv, hdu, hdv]
    have hdiff_exp : Real.exp s - Real.exp (-s) = 2 * Real.sinh s := by
      rw [Real.sinh_eq]; ring
    field_simp
    nlinarith [hdiff_exp]
  refine ⟨u, v, hu_pos, huv, ?_, ?_⟩
  · rw [← hlnv, Real.exp_log hv_pos]
  · rw [← hlnu, Real.exp_log hu_pos]

/-- Exact Paper II bifurcation theorem (Section 7.2, line 2090 & Section 9.1): For `d₀ > 0`,
the alternating tree map `y ↦ e^{-d₀ y}` admits a nontrivial two-cycle `0 < u < v`
(`e^{-d₀ u} = v` and `e^{-d₀ v} = u`) if and only if `d₀ > e`. In particular, no two-cycle
exists on the uniqueness regime `0 < d₀ ≤ e`, while a two-cycle exists for every `d₀ > e`. -/
theorem twoCycle_iff_gt_exp {d0 : ℝ} (hd0 : 0 < d0) :
    (∃ u v : ℝ, 0 < u ∧ u < v ∧ Real.exp (-d0 * u) = v ∧ Real.exp (-d0 * v) = u) ↔
    Real.exp 1 < d0 :=
  ⟨fun ⟨_, _, hu, huv, h1, h2⟩ => twoCycle_threshold_gt_exp hd0 hu huv h1 h2,
   fun h => twoCycle_exists_gt_exp h⟩

/-- Exact Paper II uniqueness (Section 7.2, line 2094): For `d₀ ∈ (0, e]` and `t ∈ [0, 1]`,
putting `w := lambertWRoot d₀`, there is a unique `z ∈ [w², w]` satisfying the coupled
two-future recursion `z = w² e^{t d₀ z}`. -/
theorem coupled_fixed_point_existsUnique {d0 t : ℝ} (hd0 : d0 ∈ Ioc (0 : ℝ) (Real.exp 1))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let w := lambertWRoot d0
    ∃! z, z ∈ Icc (w ^ 2) w ∧ z = w ^ 2 * Real.exp (t * d0 * z) := by
  intro w
  have hd0_nn : 0 ≤ d0 := le_of_lt hd0.1
  have hw_spec := lambertWRoot_spec hd0_nn
  have hw_pos : 0 < w := hw_spec.1.1
  have hw_le1 : w ≤ 1 := hw_spec.1.2
  have hdw_le1 : d0 * w ≤ 1 :=
    (lambertWRoot_mono_and_threshold.2.2.2.2 d0 hd0_nn).1.mp hd0.2
  have hw2_le_w : w ^ 2 ≤ w := by nlinarith
  have hdw_pos : 0 < d0 * w := mul_pos hd0.1 hw_pos
  have htdw_le : t * d0 * w ≤ d0 * w := by
    have : t * (d0 * w) ≤ 1 * (d0 * w) := mul_le_mul_of_nonneg_right ht.2 (le_of_lt hdw_pos)
    linarith
  let F : ℝ → ℝ := fun z => z - w ^ 2 * Real.exp (t * d0 * z)
  have hF_deriv : ∀ z : ℝ, HasDerivAt F (1 - t * d0 * w ^ 2 * Real.exp (t * d0 * z)) z := by
    intro z
    have h1 : HasDerivAt (fun x => Real.exp (t * d0 * x)) (Real.exp (t * d0 * z) * (t * d0)) z := by
      have hm : HasDerivAt (fun x : ℝ => t * d0 * x) (t * d0) z := by
        simpa using (hasDerivAt_id' z).const_mul (t * d0)
      simpa using hm.exp
    convert (hasDerivAt_id' z).fun_sub (h1.const_mul (w ^ 2)) using 1
    ring
  have hF_mono : StrictMonoOn F (Icc (w ^ 2) w) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (w ^ 2) w)
    · exact fun z _ => (hF_deriv z).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hF_deriv z).deriv]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hexp_lt : Real.exp (t * d0 * z) < Real.exp (t * d0 * w) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz.2 (mul_pos ht_pos hd0.1))
        have hexp_w_le : Real.exp (t * d0 * w) ≤ Real.exp (d0 * w) :=
          Real.exp_le_exp.mpr htdw_le
        have hw_exp : w * Real.exp (d0 * w) = 1 := by
          have hexp_mul : Real.exp (-d0 * w) * Real.exp (d0 * w) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          calc w * Real.exp (d0 * w) = Real.exp (-d0 * w) * Real.exp (d0 * w) := by
                rw [← hw_spec.2]
            _ = 1 := hexp_mul
        have hcoef_pos : 0 < t * d0 * w ^ 2 := mul_pos (mul_pos ht_pos hd0.1) (sq_pos_of_pos hw_pos)
        have hlt1 : t * d0 * w ^ 2 * Real.exp (t * d0 * z) <
            t * d0 * w ^ 2 * Real.exp (t * d0 * w) :=
          mul_lt_mul_of_pos_left hexp_lt hcoef_pos
        have hle2 : t * d0 * w ^ 2 * Real.exp (t * d0 * w) ≤
            t * d0 * w ^ 2 * Real.exp (d0 * w) :=
          mul_le_mul_of_nonneg_left hexp_w_le (le_of_lt hcoef_pos)
        have hsimp : t * d0 * w ^ 2 * Real.exp (d0 * w) = t * (d0 * w) * (w * Real.exp (d0 * w)) := by
          ring
        rw [hsimp, hw_exp, mul_one] at hle2
        have hle3 : t * (d0 * w) ≤ 1 := by nlinarith [ht.1, ht.2, hdw_le1, hdw_pos]
        linarith
  have hF_low : F (w ^ 2) ≤ 0 := by
    simp only [F]
    have harg_nn : 0 ≤ t * d0 * w ^ 2 := mul_nonneg (mul_nonneg ht.1 hd0_nn) (sq_nonneg w)
    have h1 : 1 ≤ Real.exp (t * d0 * w ^ 2) := Real.one_le_exp harg_nn
    nlinarith [sq_pos_of_pos hw_pos]
  have hF_high : 0 ≤ F w := by
    simp only [F]
    have h1 : Real.exp (t * d0 * w) ≤ Real.exp (d0 * w) := Real.exp_le_exp.mpr htdw_le
    have hw_exp : w * Real.exp (d0 * w) = 1 := by
      have hexp_mul : Real.exp (-d0 * w) * Real.exp (d0 * w) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc w * Real.exp (d0 * w) = Real.exp (-d0 * w) * Real.exp (d0 * w) := by
            rw [← hw_spec.2]
        _ = 1 := hexp_mul
    nlinarith [sq_pos_of_pos hw_pos]
  have hcont : ContinuousOn F (Icc (w ^ 2) w) := fun z _ =>
    (hF_deriv z).continuousAt.continuousWithinAt
  obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc hw2_le_w hcont ⟨hF_low, hF_high⟩
  have hz_eq' : z = w ^ 2 * Real.exp (t * d0 * z) := by simp only [F] at hz_eq; linarith
  refine ⟨z, ⟨hz_icc, hz_eq'⟩, ?_⟩
  rintro z' ⟨hz'_icc, hz'_eq⟩
  have hFz' : F z' = 0 := by simp only [F]; linarith
  rcases lt_trichotomy z' z with hlt | heq | hgt
  · exfalso; linarith [hF_mono hz'_icc hz_icc hlt]
  · exact heq
  · exfalso; linarith [hF_mono hz_icc hz'_icc hgt]

/-- Exact Paper II integral identity (Section 7.2, line 2096, `integral_invCoupled_eq`):
For every `d₀ > 0` with `w := lambertWRoot d₀`,
`w - ∫_{w²}^{w} ln(z / w²) / (d₀ z) dz = w - (1/2) d₀ w² = treeVar d₀`. -/
theorem integral_invCoupled_eq_treeVar {d0 : ℝ} (hd0 : 0 < d0) :
    let w := lambertWRoot d0
    w - ∫ z in (w ^ 2)..w, Real.log (z / w ^ 2) / (d0 * z) = treeVar d0 := by
  intro w
  have hd0_nn : 0 ≤ d0 := le_of_lt hd0
  have hw_spec := lambertWRoot_spec hd0_nn
  have hw_pos : 0 < w := hw_spec.1.1
  have hw_le1 : w ≤ 1 := hw_spec.1.2
  have hw2_le_w : w ^ 2 ≤ w := by nlinarith
  let G : ℝ → ℝ := fun z => Real.log (z / w ^ 2) ^ 2 / (2 * d0)
  have hG_deriv : ∀ z ∈ uIcc (w ^ 2) w,
      HasDerivAt G (Real.log (z / w ^ 2) / (d0 * z)) z := by
    intro z hz
    rw [uIcc_of_le hw2_le_w] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le (sq_pos_of_pos hw_pos) hz.1
    have hq_pos : 0 < z / w ^ 2 := div_pos hz_pos (sq_pos_of_pos hw_pos)
    have h1 : HasDerivAt (fun x : ℝ => x / w ^ 2) (1 / w ^ 2) z := by
      simpa using (hasDerivAt_id' z).div_const (w ^ 2)
    have hlog := h1.log (ne_of_gt hq_pos)
    have hsq := hlog.fun_pow 2
    have hdiv := hsq.div_const (2 * d0)
    convert hdiv using 1
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    have hz_ne : z ≠ 0 := ne_of_gt hz_pos
    have hd0_ne : d0 ≠ 0 := ne_of_gt hd0
    field_simp
    ring
  have hint : IntervalIntegrable (fun z => Real.log (z / w ^ 2) / (d0 * z)) volume (w ^ 2) w := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hw2_le_w]
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le (sq_pos_of_pos hw_pos) hz.1
    have hq_ne : z / w ^ 2 ≠ 0 := ne_of_gt (div_pos hz_pos (sq_pos_of_pos hw_pos))
    have hc1 : ContinuousAt (fun x => Real.log (x / w ^ 2)) z :=
      ContinuousAt.log (continuousAt_id.div_const (w ^ 2)) hq_ne
    have hc2 : ContinuousAt (fun x => d0 * x) z := continuousAt_const.mul continuousAt_id
    exact (hc1.div hc2 (ne_of_gt (mul_pos hd0 hz_pos))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint
  have hGw2 : G (w ^ 2) = 0 := by
    simp only [G, div_self (ne_of_gt (sq_pos_of_pos hw_pos)), Real.log_one]
    norm_num
  have hGw : G w = (1 / 2 : ℝ) * d0 * w ^ 2 := by
    simp only [G]
    have hdiv : w / w ^ 2 = w⁻¹ := by
      have hw_ne : w ≠ 0 := ne_of_gt hw_pos
      field_simp
    have hlogw : Real.log w = -d0 * w := by
      change Real.log (lambertWRoot d0) = -d0 * lambertWRoot d0
      conv_lhs => rw [hw_spec.2]
      exact Real.log_exp _
    rw [hdiv, Real.log_inv, hlogw]
    have hd0_ne : d0 ≠ 0 := ne_of_gt hd0
    field_simp
  rw [hftc, hGw, hGw2, sub_zero]
  rfl

/-- Exact Paper II variance endpoints & sandwich (Section 9.1, line 2905):
`v(0) = 1`, `v(e) = 1 / (2 e) > 0`, and for every `d₀ ∈ (0, e]`,
`0 < w(d₀)² < v(d₀) < w(d₀)`. -/
theorem treeVar_endpoints_and_sandwich :
    treeVar 0 = 1 ∧
    treeVar (Real.exp 1) = 1 / (2 * Real.exp 1) ∧
    (∀ d0 ∈ Ioc (0 : ℝ) (Real.exp 1),
      0 < (lambertWRoot d0) ^ 2 ∧
      (lambertWRoot d0) ^ 2 < treeVar d0 ∧
      treeVar d0 < lambertWRoot d0) := by
  have hv0 : treeVar 0 = 1 := by
    unfold treeVar
    rw [lambertWRoot_mono_and_threshold.1]
    ring
  have hve : treeVar (Real.exp 1) = 1 / (2 * Real.exp 1) := by
    unfold treeVar
    rw [lambertWRoot_mono_and_threshold.2.1]
    have hexp_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [hinv]
    field_simp
    ring
  have hconc_pos : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < 1 - u / 2 - Real.exp (-u) := by
    let f : ℝ → ℝ := fun u => 1 - u / 2 - Real.exp (-u)
    have hf_d1 : ∀ u : ℝ, HasDerivAt f (-1 / 2 + Real.exp (-u)) u := by
      intro u
      have h1 : HasDerivAt (fun x : ℝ => 1 - x / 2) (-1 / 2) u := by
        have := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).div_const 2)
        convert this using 1; ring
      have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id' u).fun_neg.exp
      convert h1.fun_sub h2 using 1
      ring
    have hf_d2 : ∀ u : ℝ, HasDerivAt (fun x => -1 / 2 + Real.exp (-x)) (-Real.exp (-u)) u := by
      intro u
      have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id' u).fun_neg.exp
      simpa using (hasDerivAt_const u (-1 / 2 : ℝ)).fun_add h2
    have hsc : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) f := by
      apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 1)
      · exact fun u _ => (hf_d1 u).continuousAt.continuousWithinAt
      · intro u _
        change deriv (deriv f) u < 0
        have hd1 : deriv f = fun x => -1 / 2 + Real.exp (-x) := funext fun x => (hf_d1 x).deriv
        rw [hd1, (hf_d2 u).deriv]
        exact neg_lt_zero.mpr (Real.exp_pos (-u))
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : 0 < f 1 := by
      simp only [f]
      have he_gt2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      have hinv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) he_gt2
      linarith
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · exact hf1
    · have hcomb := hsc.2 ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩
        (by norm_num) (show 0 < 1 - u by linarith) hu.1 (by ring)
      have harg : (1 - u) • (0 : ℝ) + u • (1 : ℝ) = u := by simp
      rw [harg, hf0] at hcomb
      have : 0 < u * f 1 := mul_pos hu.1 hf1
      simp only [smul_eq_mul, f] at hcomb this ⊢
      linarith
  refine ⟨hv0, hve, fun d0 hd0 => ?_⟩
  have hd0_nn : 0 ≤ d0 := le_of_lt hd0.1
  have hw_spec := lambertWRoot_spec hd0_nn
  set w := lambertWRoot d0
  have hw_pos : 0 < w := hw_spec.1.1
  have hu_pos : 0 < d0 * w := mul_pos hd0.1 hw_pos
  have hu_le1 : d0 * w ≤ 1 := (lambertWRoot_mono_and_threshold.2.2.2.2 d0 hd0_nn).1.mp hd0.2
  have h1 := hconc_pos (d0 * w) ⟨hu_pos, hu_le1⟩
  have heq_w : Real.exp (-(d0 * w)) = w := by
    have : -(d0 * w) = -d0 * w := by ring
    rw [this, ← hw_spec.2]
  rw [heq_w] at h1
  refine ⟨sq_pos_of_pos hw_pos, ?_, ?_⟩
  · unfold treeVar
    nlinarith
  · unfold treeVar
    nlinarith [sq_pos_of_pos hw_pos]

/-- Exact Paper II non-extrapolation threshold (Section 9.1, line 2905): For `d₀ ≥ 0`,
`v(d₀) > 0 ↔ d₀ < 2 e²`, `v(2 e²) = 0`, and `v(d₀) < 0 ↔ d₀ > 2 e²`. -/
theorem treeVar_sign_threshold {d0 : ℝ} (hd0 : 0 ≤ d0) :
    (0 < treeVar d0 ↔ d0 < 2 * Real.exp 2) ∧
    (treeVar d0 = 0 ↔ d0 = 2 * Real.exp 2) ∧
    (treeVar d0 < 0 ↔ 2 * Real.exp 2 < d0) := by
  have hw_spec := lambertWRoot_spec hd0
  set w := lambertWRoot d0
  have hw_pos : 0 < w := hw_spec.1.1
  have hv_fac : treeVar d0 = w * (1 - (1 / 2 : ℝ) * (d0 * w)) := by
    unfold treeVar; ring
  have h2e2_nn : (0 : ℝ) ≤ 2 * Real.exp 2 := by positivity
  have hw_2e2 : lambertWRoot (2 * Real.exp 2) = Real.exp (-2) := by
    apply lambertWRoot_eq_of_eq h2e2_nn
    · exact ⟨Real.exp_pos (-2), Real.exp_le_one_iff.mpr (by norm_num)⟩
    · have hprod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
      have harg : -(2 * Real.exp 2) * Real.exp (-2) = -2 := by linarith
      rw [harg]
  have hprod_2e2 : (2 * Real.exp 2) * lambertWRoot (2 * Real.exp 2) = 2 := by
    rw [hw_2e2]
    have hprod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hpm := lambertWRoot_mono_and_threshold.2.2.2.1
  have hlt_iff : d0 * w < 2 ↔ d0 < 2 * Real.exp 2 := by
    have h := hpm.lt_iff_lt hd0 h2e2_nn
    rw [hprod_2e2] at h
    exact h
  have hgt_iff : 2 < d0 * w ↔ 2 * Real.exp 2 < d0 := by
    have h := hpm.lt_iff_lt h2e2_nn hd0
    rw [hprod_2e2] at h
    exact h
  have heq_iff : d0 * w = 2 ↔ d0 = 2 * Real.exp 2 := by
    constructor
    · intro h
      have h' : d0 * lambertWRoot d0 = (2 * Real.exp 2) * lambertWRoot (2 * Real.exp 2) := by
        rw [hprod_2e2]; exact h
      exact hpm.injOn hd0 h2e2_nn h'
    · intro h
      change d0 * lambertWRoot d0 = 2
      rw [h, hprod_2e2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hv_fac, mul_pos_iff_of_pos_left hw_pos]
    constructor <;> intro h
    · exact hlt_iff.mp (by linarith)
    · have := hlt_iff.mpr h; linarith
  · rw [hv_fac, mul_eq_zero]
    simp only [ne_of_gt hw_pos, false_or]
    constructor <;> intro h
    · exact heq_iff.mp (by linarith)
    · have := heq_iff.mpr h; linarith
  · rw [hv_fac, mul_neg_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hgt_iff.mp (by linarith)
      · exfalso; linarith
    · intro h
      have := hgt_iff.mpr h
      exact Or.inl ⟨hw_pos, by linarith⟩

private lemma continuousOn_lambertWRoot_Ici :
    ContinuousOn lambertWRoot (Ici (0 : ℝ)) := by
  intro d0 hd0
  rcases eq_or_lt_of_le hd0 with rfl | hd0_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun d hd hdist => ?_⟩
    have hd_nn : (0 : ℝ) ≤ d := hd
    have hspec := lambertWRoot_spec hd_nn
    have hw_le1 : lambertWRoot d ≤ 1 := hspec.1.2
    have hw_ge : 1 - d ≤ lambertWRoot d := by
      have h1 : 1 - d * lambertWRoot d ≤ Real.exp (-d * lambertWRoot d) := by
        have := Real.add_one_le_exp (-d * lambertWRoot d)
        linarith
      rw [← hspec.2] at h1
      have h2 : d * lambertWRoot d ≤ d := by nlinarith [hd_nn, hw_le1]
      linarith
    rw [Real.dist_eq, lambertWRoot_mono_and_threshold.1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nn] at hdist
    rw [abs_lt]
    constructor <;> linarith
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hspec := lambertWRoot_spec hd0
    set w := lambertWRoot d0
    have hw_pos : 0 < w := hspec.1.1
    have hw_lt1 : w < 1 := by
      have := lambertWRoot_mono_and_threshold.2.2.1 (le_refl 0) hd0 hd0_pos
      rwa [lambertWRoot_mono_and_threshold.1] at this
    set w₁ : ℝ := max (w / 2) (w - ε / 2)
    set w₂ : ℝ := min ((1 + w) / 2) (w + ε / 2)
    have hw₁_pos : 0 < w₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hw₁_lt : w₁ < w := max_lt (by linarith) (by linarith)
    have hw₂_gt : w < w₂ := lt_min (by linarith) (by linarith)
    have hw₂_lt1 : w₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    set d₁ : ℝ := -Real.log w₂ / w₂
    set d₂ : ℝ := -Real.log w₁ / w₁
    have hd₁_pos : 0 < d₁ :=
      div_pos (neg_pos.mpr (Real.log_neg (lt_trans hw_pos hw₂_gt) hw₂_lt1)) (lt_trans hw_pos hw₂_gt)
    have hd₂_pos : 0 < d₂ :=
      div_pos (neg_pos.mpr (Real.log_neg hw₁_pos (lt_trans hw₁_lt hw_lt1))) hw₁_pos
    have hw_d₁ : lambertWRoot d₁ = w₂ := by
      apply lambertWRoot_eq_of_eq (le_of_lt hd₁_pos) ⟨lt_trans hw_pos hw₂_gt, le_of_lt hw₂_lt1⟩
      have harg : -d₁ * w₂ = Real.log w₂ := by
        simp only [d₁]
        have hne : w₂ ≠ 0 := ne_of_gt (lt_trans hw_pos hw₂_gt)
        field_simp
      rw [harg, Real.exp_log (lt_trans hw_pos hw₂_gt)]
    have hw_d₂ : lambertWRoot d₂ = w₁ := by
      apply lambertWRoot_eq_of_eq (le_of_lt hd₂_pos) ⟨hw₁_pos, le_of_lt (lt_trans hw₁_lt hw_lt1)⟩
      have harg : -d₂ * w₁ = Real.log w₁ := by
        simp only [d₂]
        have hne : w₁ ≠ 0 := ne_of_gt hw₁_pos
        field_simp
      rw [harg, Real.exp_log hw₁_pos]
    have hanti := lambertWRoot_mono_and_threshold.2.2.1
    have hd₁_lt_d0 : d₁ < d0 := by
      by_contra h; push Not at h
      rcases eq_or_lt_of_le h with heq | hgt
      · rw [← heq] at hw_d₁; linarith
      · linarith [hanti hd0 (le_of_lt hd₁_pos) hgt]
    have hd0_lt_d₂ : d0 < d₂ := by
      by_contra h; push Not at h
      rcases eq_or_lt_of_le h with heq | hgt
      · rw [heq] at hw_d₂; linarith
      · linarith [hanti (le_of_lt hd₂_pos) hd0 hgt]
    set δ : ℝ := min (d0 - d₁) (d₂ - d0)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ_pos, fun d hd hdist => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hd1_lt : d₁ < d := by linarith [min_le_left (d0 - d₁) (d₂ - d0)]
    have hd_lt2 : d < d₂ := by linarith [min_le_right (d0 - d₁) (d₂ - d0)]
    have hlow : w₁ < lambertWRoot d := by
      rw [← hw_d₂]; exact hanti hd (le_of_lt hd₂_pos) hd_lt2
    have hhigh : lambertWRoot d < w₂ := by
      rw [← hw_d₁]; exact hanti (le_of_lt hd₁_pos) hd hd1_lt
    rw [Real.dist_eq, abs_lt]
    have hle1 : w - ε / 2 ≤ w₁ := le_max_right _ _
    have hle2 : w₂ ≤ w + ε / 2 := min_le_right _ _
    constructor <;> linarith

/-- Exact derivatives of `w(d₀)` and `v(d₀)` for `d₀ > 0` (Paper II, Section 7.2):
`w'(d₀) = -w² / (1 + d₀ w)` and `v'(d₀) = -w² (3 - d₀ w) / (2 (1 + d₀ w))`. -/
theorem lambertWRoot_and_treeVar_hasDerivAt {d0 : ℝ} (hd0 : 0 < d0) :
    let w := lambertWRoot d0
    HasDerivAt lambertWRoot (-w ^ 2 / (1 + d0 * w)) d0 ∧
    HasDerivAt treeVar (-w ^ 2 * (3 - d0 * w) / (2 * (1 + d0 * w))) d0 := by
  intro w
  have hd0_nn : 0 ≤ d0 := le_of_lt hd0
  have hw_spec := lambertWRoot_spec hd0_nn
  have hw_pos : 0 < w := hw_spec.1.1
  have hlogw : Real.log w = -d0 * w := by
    change Real.log (lambertWRoot d0) = -d0 * lambertWRoot d0
    conv_lhs => rw [hw_spec.2]
    exact Real.log_exp _
  let Φ : ℝ → ℝ := fun y => -Real.log y / y
  have hΦ_deriv : HasDerivAt Φ (-(1 + d0 * w) / w ^ 2) w := by
    have h1 : HasDerivAt (fun y => -Real.log y) (-(w⁻¹)) w :=
      (Real.hasDerivAt_log (ne_of_gt hw_pos)).fun_neg
    have hq := h1.fun_div (hasDerivAt_id' w) (ne_of_gt hw_pos)
    convert hq using 1
    rw [hlogw]
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    field_simp
    ring
  have hcont_at : ContinuousAt lambertWRoot d0 :=
    (continuousOn_lambertWRoot_Ici d0 hd0_nn).continuousAt (Ici_mem_nhds hd0)
  have hleft_inv : ∀ᶠ d in 𝓝 d0, Φ (lambertWRoot d) = d := by
    filter_upwards [Ioi_mem_nhds hd0] with d hd
    have hs := lambertWRoot_spec (le_of_lt hd)
    have hlogd : Real.log (lambertWRoot d) = -d * lambertWRoot d := by
      conv_lhs => rw [hs.2]
      exact Real.log_exp _
    simp only [Φ, hlogd]
    have hne : lambertWRoot d ≠ 0 := ne_of_gt hs.1.1
    field_simp
  have hden_ne : -(1 + d0 * w) / w ^ 2 ≠ 0 := by
    apply div_ne_zero
    · linarith [mul_pos hd0 hw_pos]
    · exact ne_of_gt (sq_pos_of_pos hw_pos)
  have hw_deriv : HasDerivAt lambertWRoot (-w ^ 2 / (1 + d0 * w)) d0 := by
    have hinv := hΦ_deriv.of_local_left_inverse hcont_at hden_ne hleft_inv
    convert hinv using 1
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    have h1p : 1 + d0 * w ≠ 0 := by linarith [mul_pos hd0 hw_pos]
    field_simp
  have hv_deriv : HasDerivAt treeVar (-w ^ 2 * (3 - d0 * w) / (2 * (1 + d0 * w))) d0 := by
    unfold treeVar
    have hsq : HasDerivAt (fun x => (lambertWRoot x) ^ 2)
        (2 * w * (-w ^ 2 / (1 + d0 * w))) d0 := by
      simpa [pow_one] using hw_deriv.fun_pow 2
    have hmul : HasDerivAt (fun x => (1 / 2 : ℝ) * x * (lambertWRoot x) ^ 2)
        (((1 / 2 : ℝ) * 1) * w ^ 2 +
          ((1 / 2 : ℝ) * d0) * (2 * w * (-w ^ 2 / (1 + d0 * w)))) d0 := by
      have ha : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * 1) d0 :=
        (hasDerivAt_id' d0).const_mul (1 / 2 : ℝ)
      exact ha.fun_mul hsq
    convert hw_deriv.fun_sub hmul using 1
    have h1p : 1 + d0 * w ≠ 0 := by linarith [mul_pos hd0 hw_pos]
    field_simp
    ring
  exact ⟨hw_deriv, hv_deriv⟩

/-- Exact monotonicity, strict convexity, and small-`d₀` / endpoint tangent bounds for
`v(d₀)` on `[0, e]`: `v` is strictly decreasing and strictly convex on `[0, e]`, with
`1 - (3/2) d₀ < v(d₀)` on `(0, e]` and `1 / (2 e) + (e - d₀) / (2 e²) ≤ v(d₀)` on `[0, e]`. -/
theorem treeVar_strictAnti_strictConvex_and_bounds :
    StrictAntiOn treeVar (Icc (0 : ℝ) (Real.exp 1)) ∧
    StrictConvexOn ℝ (Icc (0 : ℝ) (Real.exp 1)) treeVar ∧
    (∀ d0 ∈ Ioc (0 : ℝ) (Real.exp 1), 1 - (3 / 2 : ℝ) * d0 < treeVar d0) ∧
    (∀ d0 ∈ Icc (0 : ℝ) (Real.exp 1),
      1 / (2 * Real.exp 1) + (Real.exp 1 - d0) / (2 * Real.exp 1 ^ 2) ≤ treeVar d0) := by
  have hcont_v : ContinuousOn treeVar (Icc (0 : ℝ) (Real.exp 1)) := by
    unfold treeVar
    have hc : ContinuousOn lambertWRoot (Icc (0 : ℝ) (Real.exp 1)) :=
      continuousOn_lambertWRoot_Ici.mono (fun x hx => hx.1)
    exact hc.sub ((continuousOn_const.mul continuousOn_id).mul (hc.pow 2))
  have hderiv_v_neg : ∀ d0 ∈ Ioo (0 : ℝ) (Real.exp 1), deriv treeVar d0 < 0 := by
    intro d0 hd0
    rw [(lambertWRoot_and_treeVar_hasDerivAt hd0.1).2.deriv]
    have hw_pos : 0 < lambertWRoot d0 := (lambertWRoot_spec (le_of_lt hd0.1)).1.1
    have hdw_le1 : d0 * lambertWRoot d0 ≤ 1 :=
      (lambertWRoot_mono_and_threshold.2.2.2.2 d0 (le_of_lt hd0.1)).1.mp (le_of_lt hd0.2)
    have hnum : -(lambertWRoot d0) ^ 2 * (3 - d0 * lambertWRoot d0) < 0 := by
      have : 0 < (lambertWRoot d0) ^ 2 * (3 - d0 * lambertWRoot d0) :=
        mul_pos (sq_pos_of_pos hw_pos) (by linarith)
      linarith
    have hden : 0 < 2 * (1 + d0 * lambertWRoot d0) := by nlinarith [hd0.1, hw_pos]
    exact div_neg_of_neg_of_pos hnum hden
  have hanti_v : StrictAntiOn treeVar (Icc (0 : ℝ) (Real.exp 1)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.exp 1)) hcont_v
    intro d0 hd0
    rw [interior_Icc] at hd0
    exact hderiv_v_neg d0 hd0
  have hderiv_v_mono : StrictMonoOn (deriv treeVar) (Ioo (0 : ℝ) (Real.exp 1)) := by
    intro d₁ hd₁ d₂ hd₂ hlt
    rw [(lambertWRoot_and_treeVar_hasDerivAt hd₁.1).2.deriv,
        (lambertWRoot_and_treeVar_hasDerivAt hd₂.1).2.deriv]
    set w₁ := lambertWRoot d₁
    set w₂ := lambertWRoot d₂
    set u₁ := d₁ * w₁
    set u₂ := d₂ * w₂
    have hw₁_pos : 0 < w₁ := (lambertWRoot_spec (le_of_lt hd₁.1)).1.1
    have hw₂_pos : 0 < w₂ := (lambertWRoot_spec (le_of_lt hd₂.1)).1.1
    have hw_lt : w₂ < w₁ := lambertWRoot_mono_and_threshold.2.2.1 (le_of_lt hd₁.1) (le_of_lt hd₂.1) hlt
    have hu_lt : u₁ < u₂ := lambertWRoot_mono_and_threshold.2.2.2.1 (le_of_lt hd₁.1) (le_of_lt hd₂.1) hlt
    have hu₁_pos : 0 < u₁ := mul_pos hd₁.1 hw₁_pos
    have hu₂_le1 : u₂ ≤ 1 :=
      (lambertWRoot_mono_and_threshold.2.2.2.2 d₂ (le_of_lt hd₂.1)).1.mp (le_of_lt hd₂.2)
    have hden₁ : 0 < 2 * (1 + u₁) := by linarith
    have hden₂ : 0 < 2 * (1 + u₂) := by linarith
    have hfrac : w₂ ^ 2 * (3 - u₂) / (2 * (1 + u₂)) < w₁ ^ 2 * (3 - u₁) / (2 * (1 + u₁)) := by
      rw [div_lt_div_iff₀ hden₂ hden₁]
      have hsq : w₂ ^ 2 < w₁ ^ 2 := by nlinarith
      have hfac1 : (3 - u₂) * (1 + u₁) < (3 - u₁) * (1 + u₂) := by nlinarith
      have hpos_rhs : 0 < (3 - u₁) * (1 + u₂) := by nlinarith
      have hpos_lhs : 0 < (3 - u₂) * (1 + u₁) := by nlinarith
      nlinarith
    have hneg1 : -w₁ ^ 2 * (3 - u₁) / (2 * (1 + u₁)) = -(w₁ ^ 2 * (3 - u₁) / (2 * (1 + u₁))) := by
      ring
    have hneg2 : -w₂ ^ 2 * (3 - u₂) / (2 * (1 + u₂)) = -(w₂ ^ 2 * (3 - u₂) / (2 * (1 + u₂))) := by
      ring
    linarith
  have hconvex_v : StrictConvexOn ℝ (Icc (0 : ℝ) (Real.exp 1)) treeVar := by
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 (Real.exp 1)) hcont_v
    rw [interior_Icc]
    exact hderiv_v_mono
  have hderiv_bounds : ∀ d0 ∈ Ioo (0 : ℝ) (Real.exp 1),
      -(3 / 2 : ℝ) < deriv treeVar d0 ∧ deriv treeVar d0 < -1 / (2 * Real.exp 1 ^ 2) := by
    intro d0 hd0
    rw [(lambertWRoot_and_treeVar_hasDerivAt hd0.1).2.deriv]
    set w := lambertWRoot d0
    set u := d0 * w
    have hw_pos : 0 < w := (lambertWRoot_spec (le_of_lt hd0.1)).1.1
    have hw_lt1 : w < 1 := by
      have := lambertWRoot_mono_and_threshold.2.2.1 (le_refl 0) (le_of_lt hd0.1) hd0.1
      rwa [lambertWRoot_mono_and_threshold.1] at this
    have hw_gt_einv : Real.exp (-1) < w := by
      have := lambertWRoot_mono_and_threshold.2.2.1 (le_of_lt hd0.1) (le_of_lt (Real.exp_pos 1)) hd0.2
      rwa [lambertWRoot_mono_and_threshold.2.1] at this
    have hu_pos : 0 < u := mul_pos hd0.1 hw_pos
    have hu_lt1 : u < 1 := by
      have := lambertWRoot_mono_and_threshold.2.2.2.1 (le_of_lt hd0.1) (le_of_lt (Real.exp_pos 1)) hd0.2
      have hpe : Real.exp 1 * lambertWRoot (Real.exp 1) = 1 := by
        rw [lambertWRoot_mono_and_threshold.2.1, ← Real.exp_add]; norm_num
      linarith
    have hden : 0 < 2 * (1 + u) := by linarith
    constructor
    · rw [lt_div_iff₀ hden]
      have hsq_lt1 : w ^ 2 < 1 := by nlinarith
      nlinarith
    · rw [div_lt_div_iff₀ hden (by positivity)]
      have heinv_sq : Real.exp (-1) ^ 2 * Real.exp 1 ^ 2 = 1 := by
        have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
        calc Real.exp (-1) ^ 2 * Real.exp 1 ^ 2 = (Real.exp (-1) * Real.exp 1) ^ 2 := by ring
          _ = 1 := by rw [h1]; norm_num
      have hw_sq_gt : Real.exp (-1) ^ 2 < w ^ 2 := by nlinarith [Real.exp_pos (-1)]
      have h1 : 1 < w ^ 2 * Real.exp 1 ^ 2 := by nlinarith [sq_pos_of_pos (Real.exp_pos 1)]
      have h2 : 1 + u < 3 - u := by linarith
      nlinarith [sq_pos_of_pos (Real.exp_pos 1)]
  have hlow_zero : ∀ d0 ∈ Ioc (0 : ℝ) (Real.exp 1), 1 - (3 / 2 : ℝ) * d0 < treeVar d0 := by
    intro d0 hd0
    have hcont_sub : ContinuousOn treeVar (Icc (0 : ℝ) d0) :=
      hcont_v.mono (fun x hx => ⟨hx.1, le_trans hx.2 hd0.2⟩)
    have hdiff_sub : DifferentiableOn ℝ treeVar (Ioo (0 : ℝ) d0) := fun x hx =>
      (lambertWRoot_and_treeVar_hasDerivAt hx.1).2.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope treeVar hd0.1 hcont_sub hdiff_sub
    have hc_mem : c ∈ Ioo (0 : ℝ) (Real.exp 1) := ⟨hc.1, lt_of_lt_of_le hc.2 hd0.2⟩
    have hbd := (hderiv_bounds c hc_mem).1
    rw [hmv, treeVar_endpoints_and_sandwich.1, sub_zero, lt_div_iff₀ hd0.1] at hbd
    linarith
  have hlow_exp : ∀ d0 ∈ Icc (0 : ℝ) (Real.exp 1),
      1 / (2 * Real.exp 1) + (Real.exp 1 - d0) / (2 * Real.exp 1 ^ 2) ≤ treeVar d0 := by
    intro d0 hd0
    rcases eq_or_lt_of_le hd0.2 with rfl | hd0_lt
    · rw [treeVar_endpoints_and_sandwich.2.1]; simp
    · have hcont_sub : ContinuousOn treeVar (Icc d0 (Real.exp 1)) :=
        hcont_v.mono (fun x hx => ⟨le_trans hd0.1 hx.1, hx.2⟩)
      have hdiff_sub : DifferentiableOn ℝ treeVar (Ioo d0 (Real.exp 1)) := fun x hx =>
        (lambertWRoot_and_treeVar_hasDerivAt (lt_of_le_of_lt hd0.1 hx.1)).2.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope treeVar hd0_lt hcont_sub hdiff_sub
      have hc_mem : c ∈ Ioo (0 : ℝ) (Real.exp 1) := ⟨lt_of_le_of_lt hd0.1 hc.1, hc.2⟩
      have hbd := (hderiv_bounds c hc_mem).2
      rw [hmv, treeVar_endpoints_and_sandwich.2.1] at hbd
      have hdiff_pos : 0 < Real.exp 1 - d0 := by linarith
      rw [div_lt_div_iff₀ hdiff_pos (by positivity)] at hbd
      have hmul : (Real.exp 1 - d0) / (2 * Real.exp 1 ^ 2) <
          treeVar d0 - 1 / (2 * Real.exp 1) := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
  exact ⟨hanti_v, hconvex_v, hlow_zero, hlow_exp⟩

/-- Exact Paper II intensity integral identity (Section 7.2, line 2100): For every `d₀ ≥ 0`,
`∫ s in 0..d₀, lambertWRoot s = d₀ w(d₀) + (1/2) (d₀ w(d₀))²`. -/
theorem integral_lambertWRoot_eq {d0 : ℝ} (hd0 : 0 ≤ d0) :
    ∫ s in (0 : ℝ)..d0, lambertWRoot s =
      d0 * lambertWRoot d0 + (1 / 2 : ℝ) * (d0 * lambertWRoot d0) ^ 2 := by
  let F : ℝ → ℝ := fun s => s * lambertWRoot s + (1 / 2 : ℝ) * (s * lambertWRoot s) ^ 2
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) d0) := by
    have hc : ContinuousOn lambertWRoot (Icc (0 : ℝ) d0) :=
      continuousOn_lambertWRoot_Ici.mono (fun x hx => hx.1)
    have hp := continuousOn_id.mul hc
    exact hp.add (continuousOn_const.mul (hp.pow 2))
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) d0, HasDerivAt F (lambertWRoot s) s := by
    intro s hs
    set w := lambertWRoot s
    have hw_d := (lambertWRoot_and_treeVar_hasDerivAt hs.1).1
    have hsw : HasDerivAt (fun x => x * lambertWRoot x)
        (1 * w + s * (-w ^ 2 / (1 + s * w))) s :=
      (hasDerivAt_id' s).fun_mul hw_d
    have hsq := hsw.fun_pow 2
    have hcomb := hsw.fun_add (hsq.const_mul (1 / 2 : ℝ))
    convert hcomb using 1
    have hw_pos : 0 < w := (lambertWRoot_spec (le_of_lt hs.1)).1.1
    have h1p : 1 + s * lambertWRoot s ≠ 0 := by
      have : 0 < s * lambertWRoot s := mul_pos hs.1 hw_pos
      linarith
    have h1p' : 1 + lambertWRoot s * s ≠ 0 := by rwa [mul_comm]
    dsimp only [w]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hint : IntervalIntegrable lambertWRoot volume 0 d0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd0]
    exact continuousOn_lambertWRoot_Ici.mono (fun x hx => hx.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd0 hF_cont hF_deriv hint
  have hF0 : F 0 = 0 := by simp [F]
  rw [hftc, hF0, sub_zero]

end ChiGnp.PhaseMapAndLambertW
