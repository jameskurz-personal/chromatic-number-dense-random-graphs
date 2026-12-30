# Paper II Lean 4.37.0 Companion Library: Statement-Fidelity & Audit Manifest

- **Manuscript:** *The Chromatic Number of Dense Random Graphs: Packing Transitions and Exact Formulas* (Paper II, `chromatic-number-dense-random-graphs`)
- **Author:** James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher
- **Toolchain:** `leanprover/lean4:v4.37.0` with Mathlib `v4.37.0`
- **Library Scope:** **114 / 114** audited public theorems across 4 standalone Mathlib-only modules (`Section33Fortress.lean`: 38; `PhaseMapAndLambertW.lean`: 25; `JammedAndFractionalCore.lean`: 25; `BoundaryAndSteinCore.lean`: 26), audited in full by `Audit.lean`
- **Palomar & Axiom Discipline:** Every `.lean` file begins with `module` on line 1; **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** `unsafe`, **0** custom axioms; all **114 / 114** public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`
- **Shared Companion Modules:** The 88 discrete-Gaussian analytic phase-diagram theorems (`ChiGnp/PhaseDiagramAllP.lean`, `ChiGnp/V62AllPBounds.lean`, `ChiGnp/V7BoundaryBounds.lean`) remain in companion Paper I (`chromatic-number-random-graphs`) without duplication.

---

## Summary of Verification Gates

| Gate | Command / Check | Status |
| :--- | :--- | :--- |
| Gate 1: Integrity & hygiene | `SHA256SUMS.txt` verified; line 1 = `module` on all 5 `.lean` files; 0 `sorry` / `admit` / `native_decide` / `unsafe` / custom `axiom` | **PASS** |
| Gate 2: Strict build | `lake build --wfail` (0 errors, 0 warnings; unified build timings recorded below) | **PASS** |
| Gate 3: Independent kernel replay | `lake env leanchecker --fresh -v Audit` (exit 0; replay time recorded below) | **PASS** |
| Gate 4: 100% axiom audit | `lake env lean Audit.lean` (114 / 114 distinct public theorems strictly within `[propext, Classical.choice, Quot.sound]`) | **PASS** |

*Unified verification timings (Lean 4.37.0, single-threaded `LEAN_NUM_THREADS=1`):* Cold `lake build --wfail` completed in **11s** (7,271 jobs; `Section33Fortress`: 1.3s, `PhaseMapAndLambertW`: 3.4s, `JammedAndFractionalCore`: 2.5s, `BoundaryAndSteinCore`: 1.9s, `Audit`: 0.65s); full 4-gate `./verify_all.sh` including `lake env leanchecker --fresh -v Audit` and 114/114 axiom verification completed in **3m 50s** (230s) with exit code 0.

---

## Explicit Paper-Only Scope Boundaries

This Lean 4.37.0 companion library verifies exact real-analytic phase-map and Lambert-W identities, finite-graph combinatorial and linear-programming theorems on genuine `SimpleGraph (Fin n)` and Mathlib's `G.chromaticNumber`, and exact finite probability-space identities. It does **not** formalize or claim to close the following paper-only asymptotic and probabilistic results, which are proved by conventional mathematical argument in `../paper/paper.pdf`:

1. **Discrete-Gaussian phase portrait and feasible-band asymptotics:** The tilted distribution $P_{H,m}$ (strict convexity of $P_m(0)$, uniqueness of $x_c(H)$, prefix slack cascade, bathtub optimality, proved in companion Paper I's `ChiGnp/PhaseDiagramAllP.lean`) and all asymptotic feasible-band probabilistic arguments (three-layer local comparison, Gaussian CLTs, profile rigidity, equitable gap in Sections 6 and 7) remain outside this directory's Lean scope.
2. **Saturated-phase probabilistic residual completion and whp Berge-acyclicity (`sec:saturated`):** FKNP spread containment, stopped-history coupling, deterministic $Q \le n^{-c}$ estimates, Arratia-Goldstein-Gordon TV bounds, whp Berge-acyclicity of $\mathcal{H}_a(G_-)$, and the saturated Gaussian CLT (`cor:v6-saturated-clt`) remain paper-only. Lean verifies the exact deterministic LP lower bound, exact Berge-acyclic integrality $\nu^*(\mathcal{H}) = \nu(\mathcal{H})$, and the exact round-up deduction $\chi(G) = \lceil\chi_f(G)\rceil$.
3. **Jammed-phase probabilistic embedding, CLT, and random-matrix LP witness (`sec:jammed`):** Independent-menu geometry, exterior pads, spatial hypercontractivity, pivotal hybrid interpolation, winner-conditioned $o(n^{-4})$ Bernoulli embedding, Fourier resampled-noise variance bounds, Neumann-series trace-moment existence of a strictly positive fractional perfect $b$-matching, and top-layer conditioning CLT convergence remain paper-only. Lean verifies the exact deterministic jammed packing identities, exact weighted packing LP value and absence of cheap $b$-subsets given structural witnesses, residual deletion and deficit obstruction bounds, and exact finite `G(n, p)` / `G(n, m)` conditioning identities.
4. **Endpoint collapse windows and Theorem 9.4 (`sec:collapse`, `thm:C0-graph-lift`):** Local tree convergence for $d_0 \le e$, bipartite component repair for diverging $D$, pre-wrap Stirling asymptotics, Poisson-Bernoulli random-intersection equivalence, sequential overlap sums, and monotone two-cut coupling remain paper-only. Lean verifies the exact Lambert-W fixed-point, two-cycle threshold $d_0 = e$, and variance $v(d_0)$ identities, plus the exact finite-space Cauchy-Schwarz, tower-law, law-of-total-variance, $L^2$-to-$W_1$, and raw-variance transfer bounds.
5. **Phase-boundary and upper zero-score front asymptotics (Sections 10.7 and 10.8):** Full-density sequential winner-conditioned embedding, McDiarmid tails, unrestricted loop switching, four-range Stirling/Laplace summation of $\sum_j \widehat{T}_j(\mathbf{D})$, thinning-semigroup second-difference bounds $\|\Delta_i\Delta_j g\|_\infty \le C P / \sqrt{\mu_i\mu_j}$, convex Berry-Esseen approximation, weighted second-moment residual completion (`prop:gbplus-residual-comp`), and distributional convergence ($\xrightarrow{d}$) remain paper-only. Lean verifies the general Maclaurin inequality, multiplicative domination of $\widehat{T}_j(\mathbf{D})$, exact near-diagonal regular ratios, fourth-order inverse-degree and typical-degree cancellations, finite bivariate Chen-Stein identities, linearized max-root identities, deterministic saturation ceiling pinning, and unfolding covariance identities.

---

## Aggregate Fidelity Breakdown (114 / 114 Public Theorems)

| Module | `exact paper statement` | `finite core` | `algebraic sub-step` | Total |
| :--- | ---: | ---: | ---: | ---: |
| `Section33Fortress.lean` | 8 | 22 | 8 | **38** |
| `PhaseMapAndLambertW.lean` | 22 | 0 | 3 | **25** |
| `JammedAndFractionalCore.lean` | 9 | 15 | 1 | **25** |
| `BoundaryAndSteinCore.lean` | 3 | 15 | 8 | **26** |
| **Total** | **42** | **52** | **20** | **114** |

---

## Module 1A: `ChiGnp.Section33Fortress` (38 / 38 Public Theorems)

Exact finite graph-level probability and combinatorial core over genuine `SimpleGraph (Fin n)` and Mathlib's `G.chromaticNumber` (supporting Sections 2 and 6):

| # | Declaration (`ChiGnp.Section33Fortress.*`) | Fidelity | Axioms | Scope Note |
|---:|---|---|---|---|
| 1 | `mem_edgePairs_iff` | `finite core` | `propext, Classical.choice, Quot.sound` | Membership characterization of unordered non-diagonal pairs on `Fin n`. |
| 2 | `edgeFinset_subset_edgePairs` | `finite core` | `propext, Classical.choice, Quot.sound` | Every simple graph edge set embeds in `edgePairs n`. |
| 3 | `card_edgePairs` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact pair count `|edgePairs n| = C(n, 2)`. |
| 4 | `card_edgeFinset_le_choose_two` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Upper bound `e(G) <= C(n, 2)` for every `SimpleGraph (Fin n)`. |
| 5 | `edgeFinset_graphOfFinset` | `finite core` | `propext, Classical.choice, Quot.sound` | Round-trip edge-set bijection from subsets of `edgePairs n` to `SimpleGraph (Fin n)`. |
| 6 | `graphOfFinset_edgeFinset` | `finite core` | `propext, Classical.choice, Quot.sound` | Inverse round-trip graph bijection `graphOfFinset (G.edgeFinset) = G`. |
| 7 | `graphOfFinset_mono` | `finite core` | `propext, Classical.choice, Quot.sound` | Inclusion monotonicity of `graphOfFinset`. |
| 8 | `sum_simpleGraph_eq_sum_powerset` | `finite core` | `propext, Classical.choice, Quot.sound` | Exact summation bijection between `SimpleGraph (Fin n)` and `(edgePairs n).powerset`. |
| 9 | `gnpWeight_nonneg` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Nonnegativity of exact `G(n, p)` graph weights for `p in [0, 1]`. |
| 10 | `gnpProb_eq_exp_ind` | `finite core` | `propext, Classical.choice, Quot.sound` | Exact expectation-of-indicator identity for `gnpProb`. |
| 11 | `bernoulliWeight_nonneg` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Nonnegativity of product Bernoulli weights on finite powersets. |
| 12 | `powersetExp_mono` | `finite core` | `propext, Classical.choice, Quot.sound` | Monotonicity of finite product Bernoulli expectation. |
| 13 | `powersetExp_insert` | `finite core` | `propext, Classical.choice, Quot.sound` | Single-coordinate conditioning expansion of finite product Bernoulli expectation. |
| 14 | `powersetExp_const_one` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Total probability normalization `E[1] = 1` on finite powersets. |
| 15 | `powerset_fkg_increasing` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Exact Harris/FKG positive correlation for monotone functions on finite product spaces. |
| 16 | `gnpExp_eq_powersetExp` | `finite core` | `propext, Classical.choice, Quot.sound` | Identification of `G(n, p)` expectation with product Bernoulli expectation. |
| 17 | `gnpProb_univ` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact normalization `P_{G(n, p)}(univ) = 1`. |
| 18 | `sum_avoidsPairs_eq_powerset` | `finite core` | `propext, Classical.choice, Quot.sound` | Summation bijection for graphs avoiding a fixed forbidden-pair set `B`. |
| 19 | `gnpProb_avoidsPairs_eq` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Exact probability `P_{G(n, p)}(avoids B) = (1 - p)^{|B|}`. |
| 20 | `condAbsentExp_eq_powersetExp` | `finite core` | `propext, Classical.choice, Quot.sound` | Conditional expectation given absent pairs `B` equals free product expectation off `B`. |
| 21 | `binomial_insertion_identity` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Exact binomial and falling-factorial cancellation identity. |
| 22 | `elementary_saddle_ratio_bounds` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Elementary rational saddle-ratio monotonicity bounds. |
| 23 | `harris_weighted_exception_le` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Harris weighted exception bound `E[W * 1_{E_bad}] <= P(E_bad) * E[W]` for decreasing `E_bad` and increasing `W`. |
| 24 | `conditional_harris_factoring` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Conditional Harris factoring under arbitrary forced-absent pair sets `B`. |
| 25 | `harris_denominator_recovery` | `finite core` | `propext, Classical.choice, Quot.sound` | Exact denominator recovery from conditional Harris exception control. |
| 26 | `decreasing_interval_conditioning` | `finite core` | `propext, Classical.choice, Quot.sound` | Continuous antitone tail conditioning inequality on intervals. |
| 27 | `antitone_interval_conditioning_le` | `finite core` | `propext, Classical.choice, Quot.sound` | Discrete antitone conditioning comparison across adjacent intervals. |
| 28 | `two_denom_differentiation_bridge` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Two-denominator comparison bridge for conditional ratios. |
| 29 | `normalized_moment_to_chromatic_upper` | `finite core` | `propext, Classical.choice, Quot.sound` | Second-moment lower bound on proper `k`-colouring existence transferring to `G.chromaticNumber <= k`. |
| 30 | `finite_planting_cardinality_inclusion` | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite planting cardinality inclusion for independent-set families. |
| 31 | `finite_planting_cardinality_inclusion_matchings` | `finite core` | `propext, Classical.choice, Quot.sound` | Specialized finite planting cardinality inclusion for disjoint matchings. |
| 32 | `card_graphsWithEdges` | `finite core` | `propext, Classical.choice, Quot.sound` | Exact cardinality `|{G : e(G) = m}| = C(C(n, 2), m)`. |
| 33 | `gnpProb_slice_eq` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Exact `G(n, p)` edge-count slice probability `C(C(n, 2), m) p^m (1 - p)^{C(n, 2) - m}`. |
| 34 | `gnpProb_slice_pos` | `finite core` | `propext, Classical.choice, Quot.sound` | Strict positivity of every edge-count slice `0 <= m <= C(n, 2)` for `p in (0, 1)`. |
| 35 | `gnp_to_gnm_slice_transfer` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Exact multiplicative `G(n, p)` to `G(n, m)` slice transfer bound. |
| 36 | `gnp_to_gnm_slice_transfer_div` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Divided `G(n, p)` to `G(n, m)` slice transfer inequality. |
| 37 | `gnpProb_disjoint_winners_conditioning` | `finite core` | `propext, Classical.choice, Quot.sound` | Exact conditioning identity on pairwise disjoint independent winning sets. |
| 38 | `winner_conditioned_slice_chromatic_bridge` | `finite core` | `propext, Classical.choice, Quot.sound` | Winner-conditioned slice-to-chromatic upper bound bridge on `SimpleGraph (Fin n)`. |

---

## Module 1B: `ChiGnp.PhaseMapAndLambertW` (25 / 25 Public Theorems)

Exact deterministic real-analytic phase map, jammed-phase boundary inequalities, and Lambert-W tree-martingale equations (Sections 1, 2, 3, 5, 8, and 9):

| # | Declaration (`ChiGnp.PhaseMapAndLambertW.*`) | Paper II Reference | Fidelity | Axioms |
|---:|---|---|---|---|
| 1 | `phaseH_pos_strictAnti_bijection` | Sec. 1: $H(p) = -1/\ln(1-p) > 0$, strictly decreasing bijection $(0,1) \leftrightarrow (0,\infty)$ with inverse $1 - e^{-1/H}$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 2 | `phaseA_critical_dichotomy` | Sec. 1: $2H(p) = 1 \iff p = 1 - e^{-2}$, subcritical $2H > 1 \iff p < 1 - e^{-2}$, supercritical $2H < 1 \iff p > 1 - e^{-2}$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 3 | `phaseA_landmarks_half_and_third` | Cor. `cor:v6-saturated-clt`(b) & Thm. `thm:gbplus-front`: $A(p) = 1/2 \iff p = 1 - e^{-4}$, $A(p) = 1/3 \iff p = 1 - e^{-6}$, $A(p) \in (1/3, 1/2) \iff p \in (1 - e^{-4}, 1 - e^{-6})$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 4 | `saturated_width_exponent_drop` | Cor. `cor:v6-saturated-clt`(b): for $p \in (1 - e^{-4}, 1)$, $(2H(p), 1/2)$ is nonempty and $x/2 < 1/4 < \frac{1}{2}\max(x, 1-x)$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 5 | `phaseI_pos_and_phaseJ_strictMono` | Sec. 2.1 (`eq:intro-phase-fns`): $I(y) > 0$, $I(y)/y < 1$, strict monotonicity of $I(y)/y$ and $J_H$ on $(0,1)$, $0 < J_H(y) < 2H$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 6 | `phaseK_div_strictMono_and_gt_two_J` | Sec. 2.1 & Lem. `lem:jam-ineq`: strict monotonicity of $K_H(y)/y$ and $K_H(y) > 2 J_H(y)$ on $(0, 1)$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 7 | `phaseI_composition_identity` | Sec. 3: $I(t + (1-t)z) = I(t) + (1-t)I(z) - (1-t)z\ln(1-t)$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 8 | `jensen_packing_half_bound` | Thm. `thm:v6-global-phase`(a): $J_{u/2}(\frac{1}{1+m}) = u(1 - m\ln(1 + 1/m)) < 1/2$ for $u > 1/2$, $m = u - 1/2$ | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` |
| 9 | `allH_nearPairRatio_lt_one` | Thm. `thm:v6-global-phase`(c): $R_{\mathrm{near}}(1/H) < 1$ for every $H > 0$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 10 | `existsUnique_jammedRoot` | Sec. 2.1: unique root $m_* \in (0, A)$ of $1 - m + A\ln m = 0$ for $A \in (0, 1)$, with $e^{-1/A} < m_* \le e^{1 - 1/A}$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 11 | `xMinus_boundary_identities` | Sec. 2.1 & Sec. 8: $t_- \in (1 - 2H, 1)$, $K_H(t_-) = t_- = 1 - 2H + x_-(H)$, $J_H(t_-) = x_-(H)$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 12 | `xMinus_lt_three_tenths` | Thm. `thm:v6-global-phase`(a) & Lem. `lem:jam-ineq`: $0 < x_-(H) < \min(2H, 1 - 2H)$ and $x_-(H) < 3/10 < 1/3$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 13 | `jammed_phase_analytic_inequalities` | Lem. `lem:jam-ineq` (`eq:jam-ineq`): for $t \in (0, t_-)$, $x = J_H(t)$, $\gamma = K_H(t) - x$, $0 < x < \gamma < 1 - 2H$ and $x < x_-(H) < 3/10 < 1/3$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 14 | `jammed_score_slope_pos` | Sec. 10 (`eq:v7-PQ-exp`): $P_*(H) = x_-(H) / (m_*(2H)(1 - 2H)) > 0$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 15 | `mul_exp_strictMono_bijection_nonneg` | Sec. 9.1: $u \mapsto u e^u$ is strictly increasing on $[0, \infty)$ and bijective onto $[0, \infty)$ | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` |
| 16 | `existsUnique_lambertFixedPoint` | Sec. 1 & Sec. 9.1: unique $w \in (0, 1]$ solving $w = e^{-d_0 w}$ for $d_0 \ge 0$, equivalent to $(d_0 w) e^{d_0 w} = d_0$ for $d_0 > 0$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 17 | `lambertWRoot_mono_and_threshold` | Sec. 9.1: $w(0) = 1$, $w(e) = e^{-1}$, $w$ strictly antitone, $d_0 w(d_0)$ strictly monotone, and $d_0 \le e \iff d_0 w(d_0) \le 1 \iff e^{-1} \le w(d_0)$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 18 | `twoCycle_iff_gt_exp` | Sec. 9.1 & Sec. 11.2: nontrivial two-cycle $0 < u < v$ of $y \mapsto e^{-d_0 y}$ exists iff $d_0 > e$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 19 | `coupled_fixed_point_existsUnique` | Sec. 9.1: for $d_0 \in (0, e]$ and $t \in [0, 1]$, unique $z \in [w^2, w]$ solving $z = w^2 e^{t d_0 z}$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 20 | `integral_invCoupled_eq_treeVar` | Sec. 9.1: $w - \int_{w^2}^w \frac{\ln(z/w^2)}{d_0 z}\,dz = w - \frac{1}{2} d_0 w^2 = v(d_0)$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 21 | `treeVar_endpoints_and_sandwich` | Sec. 9.1: $v(0) = 1$, $v(e) = \frac{1}{2e}$, and $0 < w(d_0)^2 < v(d_0) < w(d_0)$ on $(0, e]$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 22 | `treeVar_sign_threshold` | Sec. 9.1: $v(d_0) > 0 \iff d_0 < 2 e^2$, $v(2 e^2) = 0$, $v(d_0) < 0 \iff d_0 > 2 e^2$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 23 | `lambertWRoot_and_treeVar_hasDerivAt` | Sec. 9.1: exact derivatives $w'(d_0) = -\frac{w^2}{1 + d_0 w}$ and $v'(d_0) = -\frac{w^2(3 - d_0 w)}{2(1 + d_0 w)}$ for $d_0 > 0$ | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` |
| 24 | `treeVar_strictAnti_strictConvex_and_bounds` | Sec. 9.1: $v$ is strictly decreasing and strictly convex on $[0, e]$, with $1 - \frac{3}{2} d_0 < v(d_0)$ on $(0, e]$ and $\frac{1}{2e} + \frac{e - d_0}{2e^2} \le v(d_0)$ on $[0, e]$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |
| 25 | `integral_lambertWRoot_eq` | Sec. 9.1: $\int_0^{d_0} w(s)\,ds = d_0 w(d_0) + \frac{1}{2}(d_0 w(d_0))^2$ for all $d_0 \ge 0$ | `exact paper statement` | `propext, Classical.choice, Quot.sound` |

---

## Module 2: `Paper2.JammedAndFractionalCore` (25 / 25 Public Theorems)

Exact finite-graph combinatorial, linear-programming, Berge-acyclic integrality, top-layer deficit, edge-monotonicity, and `G(n, p)` / `G(n, m)` conditioning foundations of Sections `sec:saturated` and `sec:jammed` on genuine `SimpleGraph (Fin n)` and `G.chromaticNumber`:

| # | Declaration (`Paper2.JammedAndFractionalCore.*`) | Fidelity | Paper II Reference | Axioms | Scope Note |
|---:|---|---|---|---|---|
| 1 | `proper_coloring_gives_fracColoring` | `finite core` | Sec. `subsec:v6-sat-roundup` | `propext, Classical.choice, Quot.sound` | Converts any proper `k`-colouring `G.Coloring (Fin k)` into an explicit fractional colouring `y` of exact total weight `k` and exact unit vertex load `1`. |
| 2 | `weak_lp_duality_fracColoring` | `exact paper statement` | Sec. `subsec:v6-sat-roundup` / `subsec:jam-endpoint` | `propext, Classical.choice, Quot.sound` | Exact weak LP duality `sum_v w(v) <= sum_{I in I(G)} y(I)` for any fractional colouring `y` and fractional dual-price weight `w` on `SimpleGraph (Fin n)`. |
| 3 | `dualPrice_le_fracChromaticNumber` | `exact paper statement` | Sec. `subsec:v6-sat-roundup` | `propext, Classical.choice, Quot.sound` | Any fractional dual-price weight `w` satisfies `sum_v w(v) <= chi_f(G)` via `sInf` of fractional colouring weights. |
| 4 | `fracChromaticNumber_le_chromaticNumber` | `exact paper statement` | Sec. `subsec:v6-sat-roundup` | `propext, Classical.choice, Quot.sound` | Exact inequality `chi_f(G) <= chi(G)` linking `fracChromaticNumber G` to Mathlib's `G.chromaticNumber` for every finite graph on `Fin n`. |
| 5 | `ceil_dualPrice_le_chromaticNumber` | `exact paper statement` | Sec. `subsec:v6-sat-roundup` | `propext, Classical.choice, Quot.sound` | Full chain `sum_v w(v) <= chi_f(G) <= chi(G)` together with integer ceiling bounds `ceil(sum_v w(v)) <= chi(G)` and `ceil(chi_f(G)) <= chi(G)`. |
| 6 | `uniform_dualPrice_alpha_bound` | `finite core` | Sec. `sec:saturated` / `sec:jammed` | `propext, Classical.choice, Quot.sound` | Uniform dual price `w(v) = 1/a` under `alpha(G) <= a` yields `n/a <= chi_f(G)` and `ceil(n/a) <= chi(G)`. |
| 7 | `fracColoring_trim_tight` | `exact paper statement` | Prop. `cor:v7-sat-roundup`, Step (1) | `propext, Classical.choice, Quot.sound` | Exact iterative weight-preserving vertex trimming converting any fractional colouring `y` into a tight fractional colouring `y'` with `sum_{I ni v} y'(I) = 1` for every `v`. |
| 8 | `fracChromatic_saturated_lp_lower_bound` | `exact paper statement` | Prop. `cor:v7-sat-roundup`, Step (1) | `propext, Classical.choice, Quot.sound` | Exact deterministic LP lower bound `(n - nu_a^*(G)) / (a - 1) <= chi_f(G)` for every finite graph with `alpha(G) <= a` (`a >= 2`). |
| 9 | `berge_acyclic_fracPack_eq_pack` | `exact paper statement` | Prop. `cor:v7-sat-roundup`, Step (2) | `propext, Classical.choice, Quot.sound` | Exact Berge-acyclic hypergraph matching integrality `nu^*(H) = nu(H)` proved by forest degree-counting and strong induction on `|H|` for any finite hypergraph `H` of nonempty sets whose bipartite incidence graph `B(H)` is `IsAcyclic`. |
| 10 | `saturated_chromatic_lower_bound` | `exact paper statement` | Sec. `subsec:v6-sat-fknp`, Thm. `thm:v6-saturated` | `propext, Classical.choice, Quot.sound` | Exact deterministic lower bound `n <= (a - 1) chi(G) + nu_a(G)` and `ceil((n - nu_a(G))/(a - 1)) <= chi(G)` for every finite graph with `alpha(G) <= a` (`a >= 2`). |
| 11 | `saturated_packing_cover_exact` | `finite core` | Sec. `subsec:v6-sat-fknp`, Thm. `thm:v6-saturated` | `propext, Classical.choice, Quot.sound` | Exact equality `chi(G) = ceil((n - nu_a(G))/(a - 1))` given a maximum `a`-packing `M` and a residual colouring of `G[residualPool M]` using `ceil((n - a nu_a)/(a - 1))` colours. |
| 12 | `saturated_exact_roundup_from_fracPack` | `finite core` | Prop. `cor:v7-sat-roundup` | `propext, Classical.choice, Quot.sound` | Exact integer round-up `chi(G) = ceil(chi_f(G)) = ceil((n - nu_a(G))/(a - 1))` and `chi(G) - chi_f(G) < 1` whenever `alpha(G) <= a`, `nu_a^*(G) = nu_a(G)`, and residual `(a - 1)`-completion holds. |
| 13 | `saturated_exact_roundup_from_dualPrice` | `finite core` | Prop. `cor:v7-sat-roundup` | `propext, Classical.choice, Quot.sound` | Exact saturation `chi(G) = ceil(chi_f(G)) = ceil(sum_v w(v))` and `chi(G) - chi_f(G) < 1` when a dual-price certificate `w` matches the `(a - 1)`-packing ceiling and residual completion holds. |
| 14 | `jammed_chromatic_lower_bound` | `exact paper statement` | Thm. `thm:jammed-clt`, Sec. `subsec:jam-embed` | `propext, Classical.choice, Quot.sound` | Exact deterministic jammed-phase lower bound `n <= d chi(G) + w^*(G)` and `ceil((n - w^*(G))/d) <= chi(G)` for every finite graph with `alpha(G) <= a` (`a >= 3`, `b = a - 1`, `d = a - 2`). |
| 15 | `jammed_packing_cover_exact` | `finite core` | Thm. `thm:jammed-clt`, Sec. `subsec:jam-embed` | `propext, Classical.choice, Quot.sound` | Exact jammed identity `chi(G) = ceil((n - w^*(G))/d)` given a maximum weighted `(a, b)`-packing `M` achieving `w^*(G)` and a `ceil(|residualPool M|/d)`-colouring of `G[residualPool M]`. |
| 16 | `weightedTopTwo_sandwiched_by_packNum_and_Na` | `finite core` | Sec. `subsec:jam-embed` | `propext, Classical.choice, Quot.sound` | Deterministic top-two sandwich `nu_b(G) <= w^*(G) <= nu_b(G) + 2 N_a(G)` for all `b < a`. |
| 17 | `jammed_lp_weak_duality` | `finite core` | Prop. `prop:jam-lp` | `propext, Classical.choice, Quot.sound` | Exact weak LP duality `2 sum_{W in A} x_W + sum_{W in B} x_W <= sum_v y_v` for the jammed weighted `(a, b)`-packing LP. |
| 18 | `jammed_lp_exact_value_and_no_cheap_b_set` | `finite core` | Prop. `prop:jam-lp` (a)-(b) | `propext, Classical.choice, Quot.sound` | Given pairwise-disjoint `A` (union `U`) and a fractional perfect `b`-matching on `V \ U`, proves exact LP optimum `n/b + (2 - a/b) N_a`, dual optimality of `y_0 = 2/a` on `U` and `1/b` off `U`, tightness `sum_{u in W} y_u = 2`, `y_u >= 1/b` on `U`, and `sum_{v in B} y_v >= 1` for every `b`-subset `B`. |
| 19 | `top_layer_deletion_chromatic_and_pack_bounds` | `finite core` | Prop. `prop:jam-cond-top` | `propext, Classical.choice, Quot.sound` | Exact deterministic residual deletion bounds `0 <= chi(G) - chi(G[R]) <= |M|` and `0 <= nu_b(G) - nu_b(G[R]) <= a|M|` for any disjoint independent `a`-packing `M` with `R = residualPool M`. |
| 20 | `edge_inclusion_packNum_lip_bound` | `finite core` | Sec. `subsec:v6-sat-gnm` | `propext, Classical.choice, Quot.sound` | Deterministic edge-sandwich monotonicity `chi(G_1) <= chi(G_2)`, `nu_s(G_2) <= nu_s(G_1)`, and Lipschitz bound `nu_s(G_1) - nu_s(G_2) <= N_s(G_1) - N_s(G_2)` for `G_1 <= G_2`. |
| 21 | `top_layer_deficit_obstruction_ineq` | `algebraic sub-step` | Prop. `prop:jam-cond-top` | `propext, Classical.choice, Quot.sound` | Exact algebraic deficit inequality `bd chi(G) - d(n - nu_a) >= n - b nu_b - 2b N_a + d nu_a` under `alpha(G) <= a` (`a >= 3`, `b = a - 1`, `d = a - 2`). |
| 22 | `internalPairs_card_and_gnpProb_disjoint_family` | `finite core` | Sec. `subsec:jam-embed` / `sec:saturated` | `propext, Classical.choice, Quot.sound` | Exact internal-pair count `(internalPairs M).card = sum_{I in M} C(|I|, 2)` and exact `G(n, p)` probability `P_{G_p}(allIndep M) = (1 - p)^{sum C(|I|, 2)}` for any pairwise disjoint family `M`. |
| 23 | `gnp_cond_slice_eq_gnm` | `finite core` | Sec. `subsec:jam-embed` | `propext, Classical.choice, Quot.sound` | Exact Bayes slice identity `P_{G_p}(F and e(G) = m) / P_{G_p}(e(G) = m) = P_{G_m}(F)` for every `0 < p < 1`, `m <= C(n, 2)`, and finite graph event `F`. |
| 24 | `gnm_cond_disjoint_packing_exact` | `finite core` | Sec. `subsec:jam-embed` | `propext, Classical.choice, Quot.sound` | Exact `G(n, m)` probability `C(C(n, 2) - K, m) / C(C(n, 2), m)` (with `K = sum C(|I|, 2)`) and exact conditional uniform law `P_{G_m}(F | allIndep M)` given any pairwise disjoint packing `M`. |
| 25 | `gnm_top_layer_total_probability_and_slice_transfer` | `finite core` | Prop. `prop:jam-cond-top` & Sec. `subsec:jam-embed` | `propext, Classical.choice, Quot.sound` | Exact `G(n, m)` law of total probability over complete top-layer configurations `topLayerEq a A_0`, paired with exact disjoint-winner conditioning and `G(n, p) -> G(n, m)` slice transfer. |

---

## Module 3: `Paper2.BoundaryAndSteinCore` (26 / 26 Public Theorems)

Exact finite-space probability, algebraic, combinatorial, Stein-operator, and deterministic graph-colouring cores supporting Theorem 9.4 (`thm:C0-graph-lift`) and Sections 10.7 and 10.8:

| # | Declaration (`Paper2.BoundaryAndSteinCore.*`) | Paper II Reference | Fidelity | Axioms | Scope Note |
|---:|---|---|---|---|---|
| 1 | `finProb_cauchy_schwarz` | `thm:C0-graph-lift` (Steps 2-4) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite-space Cauchy-Schwarz $(\mathbb{E}[XY])^2 \le \mathbb{E}[X^2]\mathbb{E}[Y^2]$ on any `FinProbSpace Omega`. |
| 2 | `finProb_L1_le_L2` | `thm:C0-graph-lift` (Steps 2-4) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite-space $L^1 \le L^2$ inequality $|\mathbb{E}[X]| \le \mathbb{E}[|X|] \le \|X\|_{L^2}$. |
| 3 | `finProb_L2_triangle` | `thm:C0-graph-lift` (Step 4) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite-space $L^2$ Minkowski triangle inequality $\|X + Y\|_{L^2} \le \|X\|_{L^2} + \|Y\|_{L^2}$. |
| 4 | `law_of_total_expectation` | `thm:C0-graph-lift` (Steps 2-4) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite tower identity $\mathbb{E}[\mathbb{E}[X \mid \pi]] = \mathbb{E}[X]$ for any finite partition map $\pi : \Omega \to \iota$. |
| 5 | `law_of_total_variance` | `thm:C0-graph-lift` (Steps 2-4) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite Law of Total Variance $\operatorname{Var}(X) = \mathbb{E}[\operatorname{Var}(X \mid \pi)] + \operatorname{Var}(\mathbb{E}[X \mid \pi])$ for any finite partition $\pi$. |
| 6 | `L2_lipschitz_expectation_bound` | `thm:C0-graph-lift` (3) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite $L^2$-to-$W_1$ Lipschitz transfer: $\mathbb{E}[(X - Y)^2] \le \varepsilon^2$ and $L$-Lipschitz $g$ imply $|\mathbb{E}[g(X)] - \mathbb{E}[g(Y)]| \le L\varepsilon$. |
| 7 | `variance_sqrt_sandwich` | `thm:C0-graph-lift` (2) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite standard-deviation sandwich $|\sqrt{\operatorname{Var}(X)} - \sqrt{\operatorname{Var}(Y)}| \le \|X - Y\|_{L^2}$. |
| 8 | `raw_variance_transfer_bound` | `thm:C0-graph-lift` (2) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite raw variance transfer bound $|\operatorname{Var}(X) - \operatorname{Var}(Y)| \le \|X - Y\|_{L^2}(\sqrt{\operatorname{Var}(X)} + \sqrt{\operatorname{Var}(Y)})$. |
| 9 | `elemSymm_mean_le_pow_mean` | `lem:L7-irreg-2nd` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Full general Maclaurin inequality $e_r(x) \le \binom{N}{r}((1/N)\sum_v x_v)^r$ for all $N > 0$, all $r \in \mathbb{N}$, and nonnegative $x : \mathrm{Fin}\, N \to \mathbb{R}$. |
| 10 | `cm_degFactor_eq_elemSymm` | `lem:L7-irreg-2nd` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact parallel-copy configuration-model degree-factor decomposition via elementary symmetric polynomials. |
| 11 | `cm_T_hat_maclaurin_le` | `lem:L7-irreg-2nd` (1) | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Exact multiplicative Maclaurin domination $\widehat{T}_j(\mathbf{D})\widehat{T}_m^{\mathrm{reg}} \le \widehat{T}_j^{\mathrm{reg}}\widehat{T}_m(\mathbf{D})$ for all $0 \le j \le m$, $N = mh > 0$, $D_v \ge 1$, mean $d > 1$. |
| 12 | `cm_near_diagonal_regular_ratio` | `lem:L7-irreg-2nd` (2) | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Exact falling-factorial near-diagonal ratio $\widehat{T}_{m-k}^{\mathrm{reg}} / \widehat{T}_m^{\mathrm{reg}} = \binom{m}{k}\frac{(hk)!}{k!}\frac{(d-1)^{hk}((d-1)m)_k}{((d-1)N)_{hk}}$ for arbitrary real $d > 1$ and $0 \le k \le m$. |
| 13 | `cm_inv_degree_fourth_order_expansion` | `lem:L7-irreg-2nd` (1) | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact finite fourth-order inverse-degree moment expansion for centered $\delta_v = D_v - d$. |
| 14 | `cm_cubic_cancellation_at_Nd` | `lem:L7-irreg-2nd` (1) | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact quadratic/cubic factorization vanishing at $jh = N/d$, plus global cubic upper bound $\ln(1 + u) \le u - u^2/2 + u^3/3$ for all $u > -1$. |
| 15 | `typical_degree_linear_quad_cancellation` | `prop:L7-vertical-branch` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact linear and quadratic cancellation in the simultaneous typical-degree log expansion around $D_0$. |
| 16 | `falling_factorial_log_ratio_sandwich` | `prop:L7-vertical-branch` | `finite core` | `propext, Classical.choice, Quot.sound` | Exact analytic sandwich $(N - 1)/(2d) \le \ln((Nd)^N / (Nd)_N) \le \frac{N-1}{2d}\cdot\frac{Nd}{Nd - (N-1)}$ plus critical-shift cancellation. |
| 17 | `loop_switch_empirical_variance_shift` | `lem:L7-loop-switch` (2) | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact empirical mean and variance shift for $\mathbf{D}'' = \mathbf{D} - 2\mathbf{1} + \mathbf{1}_U$. |
| 18 | `two_count_covariance_local_decomp` | `lem:gbplus-exp-stein` (2) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite covariance decomposition under local dependency neighborhoods. |
| 19 | `bernoulli_product_stein_discrepancy` | `lem:gbplus-exp-stein` (3) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact Poisson-Binomial / Bernoulli-increment Stein identity on the genuine product space `Fin N -> Bool`. |
| 20 | `bivariate_stein_local_neighborhood_identity` | `lem:gbplus-exp-stein` (3) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact bivariate Poisson Stein local-dependency representation on any `FinProbSpace Omega`. |
| 21 | `bivariate_stein_second_diff_bound` | `lem:gbplus-exp-stein` (3) | `finite core` | `propext, Classical.choice, Quot.sound` | Exact finite bivariate Chen-Stein second-difference bound via 2D discrete telescoping under $\|\Delta_i\Delta_j g\|_\infty \le M_{ij}$. |
| 22 | `gbplus_linearized_max_root_identity` | `thm:gbplus-front` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact root characterization of $K_{\mathrm{lin}}^+$, pinning $K_{\mathrm{lin}}^+ = (n - j)/b$ on $R_0 \ge 0$, and standardized bivariate max-root identity. |
| 23 | `chromatic_top_packing_ceiling_lower` | `thm:gbplus-front` (d) & `prop:L7-vertical-branch` | `finite core` | `propext, Classical.choice, Quot.sound` | Deterministic lower bound $\lceil(n - \nu_a)/b\rceil_+ \le G.\mathrm{chromaticNumber}$ over genuine `SimpleGraph (Fin n)`. |
| 24 | `gbplus_saturation_ceiling_pin` | `thm:gbplus-front` (d) | `finite core` | `propext, Classical.choice, Quot.sound` | Deterministic saturation sandwich over genuine `SimpleGraph (Fin n)`: $G.\mathrm{chromaticNumber} = \lceil(n - N_a)/b\rceil_+ = \lceil K_{\mathrm{lin}}^+\rceil_+$. |
| 25 | `unfolding_score_variance_covariance` | `thm:gbplus-front` (b)/(d), `cor:gbplus-unfolding` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact finite-space moments and covariance determinant of $R_{\mathrm{std}} = u - \rho G + \sqrt{1 - \rho^2} T$. |
| 26 | `unfolding_hinge_and_fixed_density_consistency` | `thm:gbplus-front` (b)/(d), `cor:gbplus-unfolding` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact sign and regime consistency for fixed density ($\rho = 0$) and the balanced hinge ($\rho = e^c/\sqrt{1 + e^{2c}}$). |
