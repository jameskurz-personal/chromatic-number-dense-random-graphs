# Lean 4 Companion Library (`chromatic-number-dense-random-graphs`)

This directory contains the standalone Lean 4.37.0 companion library for *The Chromatic Number of Dense Random Graphs: Packing Transitions and Exact Formulas* (Paper II). It verifies **114 public theorems** across four self-contained Mathlib-only modules with zero `sorry`, zero custom axioms, and zero compiler warnings.

## Modules

| Module | Namespace | Audited Theorems | Scope |
| :--- | :--- | ---: | :--- |
| [`Section33Fortress.lean`](Section33Fortress.lean) | `ChiGnp.Section33Fortress` | 38 | Finite `G(n, p)` and `G(n, m)` probability on `SimpleGraph (Fin n)`, powerset FKG/Harris factoring, binomial insertion, antitone conditioning, and winner-conditioned slice chromatic bridge. |
| [`PhaseMapAndLambertW.lean`](PhaseMapAndLambertW.lean) | `ChiGnp.PhaseMapAndLambertW` | 25 | Density map `H(p)` and `A(p) = 2H(p)`, critical landmarks `1 - e^{-2}`, `1 - e^{-4}`, `1 - e^{-6}`, phase functions `I`, `J_H`, `K_H`, jammed boundary `m_*` and `x_-(H) < 3/10`, and Lambert-W fixed point, `d_0 = e` threshold, and tree-martingale variance `v(d_0)`. |
| [`JammedAndFractionalCore.lean`](JammedAndFractionalCore.lean) | `Paper2.JammedAndFractionalCore` | 25 | Fractional chromatic LP weak duality, tight trimming, Berge-acyclic hypergraph matching integrality `nu^* = nu`, deterministic saturated round-up `chi = ceil(chi_f)`, jammed weighted packing and dual-price LP, top-layer deletion and deficit bounds, and exact finite `G(n, p)` / `G(n, m)` conditioning. |
| [`BoundaryAndSteinCore.lean`](BoundaryAndSteinCore.lean) | `Paper2.BoundaryAndSteinCore` | 26 | Finite probability Cauchy-Schwarz, tower law, law of total variance, `L^2`-to-`W_1` and raw-variance transfer (Theorem 9.4), general Maclaurin inequality and configuration-model degree cancellation (Section 10.7), and finite bivariate Chen-Stein identities, max-root linearization, deterministic saturation pinning, and unfolding covariance identities (Section 10.8). |
| [`Audit.lean`](Audit.lean) | root | 114 / 114 | Checks exact types (`#check`) and axiom footprints (`#print axioms`) for every public theorem across all four modules. |

The shared discrete-Gaussian phase-diagram modules (`ChiGnp/PhaseDiagramAllP.lean`, `ChiGnp/V62AllPBounds.lean`, `ChiGnp/V7BoundaryBounds.lean`, 88 theorems) remain in companion Paper I ([`chromatic-number-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-graphs)) without duplication.

## Explicit Scope Boundary

All 114 theorems verify exact deterministic real-analytic inequalities, finite-graph combinatorial and linear-programming identities over genuine `SimpleGraph (Fin n)` and `G.chromaticNumber`, and finite probability-space identities. Asymptotic graph-level probabilistic proofs (FKNP spread containment, whp Berge-acyclicity, hypercontractivity, Stirling/Laplace summations, thinning-semigroup derivative bounds, and convergence in distribution) are proved by conventional mathematical argument in [`../paper/paper.pdf`](../paper/paper.pdf). See [`FIDELITY_MANIFEST.md`](FIDELITY_MANIFEST.md) for the complete 114-theorem fidelity inventory and per-section boundaries.

## Verification

Requires Lean 4.37.0 (installed automatically via `elan` from [`lean-toolchain`](lean-toolchain)) and `python3`. Run all four verification gates (SHA-256 integrity, source hygiene, `lake build --wfail`, `lake env leanchecker --fresh -v Audit`, and 114/114 standard-axiom audit):

```bash
./verify_all.sh
```

To use pre-downloaded Mathlib oleans before building:

```bash
lake exe cache get
./verify_all.sh
```
