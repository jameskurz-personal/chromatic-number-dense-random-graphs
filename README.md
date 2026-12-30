# The Chromatic Number of Dense Random Graphs: Packing Transitions and Exact Formulas

[Paper (PDF)](paper/paper.pdf) · [LaTeX Source](paper/paper.tex) · [Lean 4 Library](lean/) · [Companion Paper I (`chromatic-number-random-graphs`)](https://github.com/jameskurz-personal/chromatic-number-random-graphs) · [Citation](CITATION.cff)

How many colours does a dense random graph need, how sharply does that number concentrate, and what do optimal colourings look like as edge density rises? Since Bollobas pinned down the leading order of the chromatic number in 1988, a single fluctuation rule has remained out of reach. Even at edge probability $p = 1/2$, Heckel and Riordan showed that the fluctuation width swings by polynomial factors as the number of vertices $n$ grows.

This paper settles the global four-phase fluctuation diagram of the chromatic number $\chi(G)$ across every fixed edge density $p \in (0, 1)$, simultaneously in the binomial random graph $G(n, p)$ and in every fixed-edge graph $G(n, \lfloor p\binom{n}{2}\rfloor)$. A sharp structural threshold separates the phase plane at $p_{\mathrm{crit}} = 1 - e^{-2} \approx 0.8647$. Below $p_{\mathrm{crit}}$, optimal colourings balance a smooth equilibrium of many class sizes in the interior of the cycle and obey a Gaussian limit law with width $n^{\max(x_n, 1 - x_n)/2 + o(1)}$. Above $p_{\mathrm{crit}}$, two exact integer formulas take over most of the cycle. Throughout the upper (saturated) phase, the chromatic number collapses to the exact integer round-up of the fractional chromatic number:

$$\chi(G) \;=\; \left\lceil\frac{n - \nu_a(G)}{a - 1}\right\rceil \;=\; \bigl\lceil \chi_f(G) \bigr\rceil \qquad \text{with high probability},$$

where $\nu_a(G)$ is the maximum number of pairwise disjoint independent sets of the top size $a$. The integrality gap $\chi(G) - \chi_f(G)$, which sits at order $n/(\ln n)^2$ throughout $p < 1 - e^{-2}$, drops abruptly below $1$ on a set of graph sizes of logarithmic density $1 - 2H$ (approaching $1$ as $p \uparrow 1$). Past $p = 1 - e^{-4} \approx 0.9817$, the fluctuation width exponent inside the saturated region drops strictly below $1/4$, ruling out any universal extension of the $p = 1/2$ scaling law to very dense graphs. Inside the upper zero-score boundary strip itself, we prove a two-sided bivariate max-root limit law and exact integer saturation across $p \in (1 - e^{-4}, 1 - e^{-6})$ and along the logarithmic balanced hinge, together with finer-scale Gaussian unfolding of the macroscopic atom at fixed density.

This manuscript is the high-density companion to [`chromatic-number-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-graphs) (Paper I), which covers densities from the sparse two-value regime up through $p_{\max} = 1 - e^{-100/143} \approx 0.503$ and includes graph-level Lean 4 theorems in the sparse and matching-sum regimes. Every elementary tool imported from Paper I is restated with a self-contained proof in Section 2 so this manuscript reads independently.

## Main results

For fixed $p \in (0, 1)$, write $H = -1/\ln(1 - p)$, $A = 2H$, $a = \max\{i : \mu_i \ge 1/\ln\ln n\}$, $b = a - 1$, $d = a - 2$, and let $x_n = \ln\mu_a/\ln n \in [0, 1]$ track the supply phase across each cycle of $a$. Every interior and boundary result below holds in both $G(n, p)$ and $G(n, \lfloor p\binom{n}{2}\rfloor)$, except Propositions 10.1 and 10.5, whose scope is stated there.

| Phase | Range of $x$ | Structure / Formula | Width Exponent | Limit Law |
| :--- | :--- | :--- | :--- | :--- |
| **Jammed** ($p > 1 - e^{-2}$) | $(0, x_-(H))$ | $\chi = \lceil(n - w^*)/d\rceil$ whp; raw $\mathrm{Var}(\nu_b) \le n^{1 - x + o(1)}$ | $(1 - x)/2$ | Gaussian |
| **Packed** (all $p$) | $(x_-(H), x_c(H)]$ | $b$-layer capped at $t_p(x)$, rest free | $(1 - x)/2$ | Gaussian |
| **Free** (all $p$) | $(x_c(H), \min(1, 2H))$ | Unconstrained discrete-Gaussian profile $P_{H, 2H - x}$ | $\frac{1}{2}\max(x, 1 - x)$ | Gaussian |
| **Saturated** ($p > 1 - e^{-2}$) | $(2H, 1)$ | $\chi = \lceil(n - \nu_a)/b\rceil = \lceil\chi_f\rceil$ whp | $x/2$ | Gaussian |

- **All-density feasible band (Theorem 1.1, Section 6).** Across the entire feasible middle band $(x_-(H), \min(1, 2H))$ for every fixed $p \in (0, 1)$, $\chi(G)$ obeys a Gaussian central limit theorem and matching width $n^{\max(x_n, 1 - x_n)/2 + o(1)}$ (extending to all integers $n$ when $p < 1 - e^{-2}$). The three-layer local comparison engine is proved uniformly for inverse-polylogarithmic residual pools $|V_M| \ge n/(\ln n)^{\beta_{\mathrm{cut}}}$, removing all conditional hypotheses from the boundary theorems.
- **Global phase portrait without cascades (Theorem 1.2, Section 3).** The packing transition $x_c(H) \in (0, \min(2H, 1/2))$ is unique for every $p \in (0, 1)$, no deeper cascade of packing transitions occurs at smaller class sizes, and no macroscopic second-moment wall appears anywhere in the feasible band.
- **Saturated integer round-up and $p = 1 - e^{-4}$ transition (Theorem 1.3 and Corollary 1.4, Section 5).** On compact subsets of $(2H, 1)$ above $p = 1 - e^{-2}$, Berge-acyclicity of the $a$-set hypergraph forces $\chi(G) = \lceil(n - \nu_a)/b\rceil = \lceil\chi_f(G)\rceil$ whp together with a Gaussian CLT on scale $\sqrt{\mu_a}/b$, pushing the width exponent $x/2$ strictly below $1/4$ on $(2H, 1/2)$ once $p > 1 - e^{-4}$.
- **Jammed exact identity, CLT, and second-order location (Theorems 1.5 and 1.6, Sections 4 and 8).** On $(0, x_-(H))$ and along $x_n \to 0$, $\chi(G) = \lceil(n - w^*)/d\rceil$ whp and obeys a Gaussian CLT in both models, with second-order location pinned to $O(A_0^2/(d\ln n))$, raw variance bound $\mathrm{Var}(\nu_b) \le n^{1 - x_n + o(1)}$, invariance under conditioning on the entire top $a$-layer ($x < 1/3$), and absence of cheap fractional dual prices. Together with the saturated phase, exact chromatic identities cover a subset of $\mathbb{N}$ of logarithmic density $1 - m_* = 1 - (1 + o(1))\sqrt{1 - p}$.
- **Profile rigidity and equitable chromatic gap (Theorem 1.7, Section 7).** Every colouring within $o(n/\ln^3 n)$ of optimal concentrates around the limiting class-size profile in total variation, forcing $\chi_{\mathrm{eq}}(G) - \chi(G) \ge c\,n/\ln^3 n$ whp across the feasible band for every fixed $p \in (0, 1)$.
- **Endpoint collapse windows and raw-$L^2$ graph lift (Theorems 1.8, 1.9, Corollary 9.2, Theorem 9.4, Section 9).** For bounded collision degree $D = \mu_r r^2/n \to d_0 \le e$, a Lambert-$W$ tree-martingale recursion gives a Gaussian CLT with variance factor $v(d_0) = w - \frac{1}{2} d_0 w^2$ ($w = e^{-d_0 w}$), while all bounded $d_0 \in [0, \infty)$ have exact fixed-confidence width order. For diverging $D \to \infty$ ($\ln D = o(\ln n)$), bipartite component repair gives a Gaussian CLT across both sides of the wrap, yielding the full left-endpoint $1$-to-$2$ multiplier across all $p \in (0, 1 - e^{-2})$. For $p > 1 - e^{-2}$ and every fixed $d \in (0, \infty)$, Theorem 9.4 establishes a raw-$L^2$ and $W_1$ graph lift equating $\mathrm{Var}_G(\chi(G))$ and $\mathbb{E}_G[\chi(G)]$ directly to the Poisson random-intersection packing model.
- **Critical density, non-zero-score boundaries, and lower vertical branch (Theorems 1.10 to 1.13, Propositions 10.1 and 10.5, Section 10).** At $p = 1 - e^{-2}$, $\chi(G) - (n - J)/h \sim_{\mathbb{P}} n(\ln\ln n + |\ln D|)/(\ln n)^3$ with endpoint Gaussian CLTs and width exponent $1/2$. On $x_-(H)$ and $x = 2H$, we prove Gaussian CLTs on negative margins down to $-S_N \ge (\ln n)^{-C_0}$, exact packing CLTs on positive margins down to $S_N \ge n^{-\xi_+}$, a four-size obstruction $\chi_4 - \chi \gtrsim n S_N^2/(\ln n)^5$ at $x_-(H)$, a shifted-score vertical-branch identity on $A \in (1/3, A_{\mathrm{mult}})$ ($A_{\mathrm{mult}} \approx 0.35870$), and an independent-$b$-menu quenched cluster-entropy upper bound up to $A_{\mathrm{coll}} \approx 0.69052$.
- **Two-sided upper zero-score front, exact saturation, and atom unfolding (Theorem 1.14 and Corollary 1.15, Section 10.8).** Across the uniqueness domain $\mathcal{D}_{\mathrm{uniq}}$ (every fixed $A \in (1/3, 1/2)$, i.e. $p \in (1 - e^{-4}, 1 - e^{-6}) \approx (0.98168, 0.99752)$, together with the full logarithmic balanced hinge $A_n = \frac{1}{2} - \frac{\ln\ln n - \ln(2e) - c}{\ln n} + o(1/\ln n)$), we prove in both $G(n, p)$ and every deterministic edge slice $G(n, m)$ the two-sided moving-origin front identity $\chi(G) = \widetilde{K}_{\mathrm{q}}^+(\nu_a, N_b) + o_{\mathbb{P}}(\sigma_{\mathrm{col}})$, the smooth bivariate max-root limit $-\frac{7}{2}\rho G + (\rho G - \sqrt{1 - \rho^2}\,T - u)_+$ along the balanced hinge, the one-sided limit $(Z - u)_+$ with atom mass $\Phi(u)$ at fixed $A \in (1/3, 1/2)$, exact integer saturation $\chi(G) = \lceil(n - \nu_a)/b\rceil$ on positive quenched score margins throughout $\mathcal{D}_{\mathrm{uniq}}$, and finer-scale Gaussian unfolding of the atom on scale $\sqrt{\mu_a}/b$ at fixed $A \in (1/3, 1/2)$.

### Open problems

Two regimes at the phase boundaries remain open for fixed $p \in (0, 1)$ (Section 11.2 also notes uniformity across $p \to 1 - e^{-2}$ and graph-level formalisation):
1. **Finite collision degree $D \to d_0 \in (e, \infty)$:** the exact width order is settled (and for $p > 1 - e^{-2}$, raw variance and distributional limits reduce identically to the Poisson random-intersection packing model via Theorem 9.4), but above $d_0 = e$ the alternating tree recursion loses uniqueness and the limiting distribution and exact variance constant remain open.
2. **Remaining zero-score boundary strips at $x_-(H)$ and $x = 2H$ ($p > 1 - e^{-2}$):** on the lower strip at $x_-(H)$, the full limiting distribution and factor-$1/(1 - A)$ scale transition across $-(\ln n)^{-C_0} < S_N < n^{-\xi_+}$ remain open outside the vertical-branch identity of Proposition 10.1 on $A \in (1/3, A_{\mathrm{mult}})$; on the upper strip at $x = 2H$, Theorem 1.14 closes $A \in (1/3, 1/2)$ and the balanced hinge, leaving open $A \in (0, 1/3]$, strictly fixed $A = 1/2$ (where top-packing collisions diverge), and $A \in (1/2, 1)$ (where exponentially many competing top packings arise).

## Running the deterministic checks

The repository includes two exact-arithmetic and combinatorial check scripts under `scripts/`, four outward-rounded 100-digit interval-arithmetic certificate suites under `verify/` (certifying Tables 2 and 3 in the paper, together with byte-identical replay against saved JSON certificates), and a four-module **114-theorem** Lean 4.37.0 companion library under `lean/`.

Run all six Python and interval-arithmetic suites under strict warning mode (`python3 -B -W error`), plus paper and Lean integrity checks, via:

```bash
./verify_all.sh --python-only
```

To run the full Lean 4.37.0 verification pipeline (SHA-256 checksums, Palomar `module` header and zero-`sorry` hygiene, `lake build --wfail`, independent kernel replay via `lake env leanchecker --fresh -v Audit`, and 114/114 standard-axiom checks), run:

```bash
./verify_all.sh --with-lean
```

Or directly inside `lean/`:

```bash
cd lean && ./verify_all.sh
```

The four standalone Mathlib-only modules in `lean/` (`Section33Fortress.lean`, 38 theorems; `PhaseMapAndLambertW.lean`, 25 theorems; `JammedAndFractionalCore.lean`, 25 theorems; `BoundaryAndSteinCore.lean`, 26 theorems) verify the deterministic phase map and Lambert-W variance equations, finite-graph fractional chromatic LP duality and Berge-acyclic hypergraph matching integrality, deterministic saturated and jammed packing identities, exact finite $G(n, p)$/$G(n, m)$ Harris and conditioning cores, configuration-model Maclaurin cancellations, and finite bivariate Chen-Stein and saturation-pinning cores (see [`lean/FIDELITY_MANIFEST.md`](lean/FIDELITY_MANIFEST.md) for the complete inventory and paper-only boundaries). The shared discrete-Gaussian analytic core (88 theorems across `ChiGnp/PhaseDiagramAllP.lean`, `ChiGnp/V62AllPBounds.lean`, and `ChiGnp/V7BoundaryBounds.lean` in Lean 4.37.0, using only the standard axioms) is maintained without duplication in companion Paper I ([`chromatic-number-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-graphs)). All asymptotic graph-level probabilistic theorems in Sections 4 to 10 are proved by conventional mathematical argument in [`paper/paper.pdf`](paper/paper.pdf).

## Repository layout

```text
chromatic-number-dense-random-graphs/
├── README.md
├── LICENSE                          # MIT License (code, Lean library, scripts, CI)
├── CITATION.cff                     # Citation metadata (ORCID 0009-0005-1784-7675)
├── verify_all.sh                    # Runs Python/interval suites, paper checks, and optional Lean gates
├── .github/workflows/verify.yml     # CI workflow running verify_all.sh
├── assets/
│   └── social-preview.png           # Repository social preview card
├── lean/
│   ├── Section33Fortress.lean       # 38 theorems: finite G(n, p)/G(n, m) FKG/Harris & slice bridge
│   ├── PhaseMapAndLambertW.lean     # 25 theorems: phase map H(p), jammed boundary, Lambert-W v(d_0)
│   ├── JammedAndFractionalCore.lean # 25 theorems: fractional LP, Berge-acyclic nu^*=nu, jammed core
│   ├── BoundaryAndSteinCore.lean    # 26 theorems: L^2 transfer, Maclaurin CM, bivariate Stein core
│   ├── Audit.lean                   # 114/114 public theorem type and standard-axiom audit
│   ├── FIDELITY_MANIFEST.md         # Per-theorem fidelity inventory and paper-only scope boundaries
│   ├── formalization.yaml           # Palomar v0.4 formalization metadata
│   ├── verify_all.sh                # 4-gate Lean build, leanchecker --fresh, and axiom verifier
│   └── SHA256SUMS.txt               # SHA-256 checksums for Lean sources and toolchain lockfiles
├── paper/
│   ├── paper.tex                    # Self-contained LaTeX source
│   ├── paper.pdf                    # Compiled manuscript
│   └── LICENSE.md                   # CC BY 4.0 notice for manuscript and docs
├── scripts/                         # Deterministic combinatorial & boundary verifiers
└── verify/                          # 100-digit outward-rounded interval certificates
```

## Building the manuscript

```bash
cd paper
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```

## Program Context

Part of **Program I: Random-Graph Coloring & Independent Sets** (`program-random-graph-coloring`). Extends [Paper I (`chromatic-number-random-graphs`)](https://github.com/jameskurz-personal/chromatic-number-random-graphs) from $p \le p_{\max} \approx 0.503$ to all fixed $p \in (0, 1)$; accompanied by [Sparse ER Independent Sets (`independent-set-fluctuations-sparse-random-graphs`)](https://github.com/jameskurz-personal/independent-set-fluctuations-sparse-random-graphs) and the full program index at [jameskurz-personal](https://github.com/jameskurz-personal/jameskurz-personal).

## About

- **Author:** James Kurz, Independent Researcher (`james.kurz@gmail.com`, ORCID [`0009-0005-1784-7675`](https://orcid.org/0009-0005-1784-7675)).
- **Companion works:** Paper I [`chromatic-number-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-graphs) (`Hexagon:2612.08071v3`, Zenodo Concept DOI `10.5281/zenodo.25644192`); archived monolithic v7.0.0 monograph (`doi:10.5281/zenodo.25776653`).
- **AI assistance and review disclosure:** AI systems (models from Anthropic, OpenAI, Google, and xAI) drafted the proofs, exposition, Lean 4 analytic modules, and Python verification scripts under the author's direction. The proofs were reviewed by several AI models from different developers, and errors found in those reviews were corrected. The author has not checked every proof line by line, and the paper has not undergone external human peer review.
- **Licensing:** Manuscript, figures, and documentation are licensed under [CC BY 4.0](paper/LICENSE.md). Code, scripts, and CI are licensed under the [MIT License](LICENSE).
