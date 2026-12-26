# R144 — Capacity in Drury–Arveson Space (full public-v3 formalization)

Exact scope locked to the public [Hexagon v3](https://hexagonmath.org/2612.07285v3), not merely to the older Lean statements or a finite-dimensional model. The source is identified in `source-lock/public-v3.sha256`. All eight numbered statements and the embedding/operator interpretation are checked against that text. This is a formalization of the stated mathematical results; the multiplier characterization explicitly excluded by the article is not asserted.

The ambient `H` is an arbitrary separable complete complex inner-product space, with its Borel measurable structure. No finite-dimensionality or fixed dimension is assumed. The complete RKHS `DruryHilbert H` is the Hilbert completion of the positive kernel form; evaluation is proved continuous and injective and the kernel reproduces. `RealKernelHilbert H` is separately constructed from the real-part kernel with the same guarantees. The orientation convention is accounted for by `paper_orientation_kernel` and `paper_orientation_norm`. The extended norm ratios are over all RKHS elements; the actual operators into Mathlib `Lp ℂ 2 μ` are constructed when bounded and their opNorm squares are exactly those ratios.

## Original numbered statements

All declarations in the table are in `R144.Actual` unless explicitly qualified otherwise. No theorem in the table assumes a proof of its conclusion, a scalar model validity proposition, or an unformalized imported theorem.

| Public v3 | Exact formal declarations | Object and quantifier check |
|---|---|---|
| Theorem 1.1 | `actual_R144_main`, `actualEmbeddingMap_norm_sq`, `actual_probability_minimum` | Every true finite positive Borel measure on the unit ball of arbitrary separable H; supremum over every nonempty compact; capacity reciprocal of attained minimum of actual Borel probability double energies. Constants 1, 17286, including infinity. |
| Lemma 2.1 | `actual_R_gram_identity`, `actual_lemma_2_1`, `rKernelEval_reproduces`, `rKernelEval_injective`, `rEmbeddingMap_norm_sq` | Every finite complex coefficient family has its quadratic form equal to a real squared norm; R≥1/2 everywhere; actual complex RHilbert, exact extended squared embedding norms C_R≤C_D≤2C_R. |
| Lemma 2.2 | `actual_probability_minimum`, `probabilityCapacity_le_two`, `actual_atomic_probability_energy_approx`, `actual_complex_R_energy`, `actual_complex_K_energy`, `actual_complex_measure_density`, `actual_conjugate_measure_apply`, `actual_ambient_complex_measure_representation` | Every nonempty compact has a minimizing actual Borel probability; 0<C≤2. Every compact Borel probability's energy approximable within any positive ε by probabilities of finite support. Every genuine finite complex measure on the compact subtype (equivalently ambient compactly supported measure) has actual Bochner integral and double kernel energy norm identity. The conjugate charge is countably additive and equals complex conjugation on each measurable set. |
| Lemma 3.1 | `actual_geometry_lemma` (uses `R144.D_quasi_triangle`, `R144.Δ_quasi_triangle`) | All three actual points of the unit ball; exact constants 2, 3. |
| Lemma 3.2 | `actual_measure_box` | Arbitrary finite positive ambient Borel measure supported on arbitrary compact F, potential ≤1 on all F; every x in ball, all real s>0: closed-support charge of open Δ-box ≤81s. No atomic-only restriction. |
| Proposition 3.3 | `actual_measure_maximum` | Same genuine measures and hypotheses; every x in the unit ball, real Bochner potential≤1440. |
| Lemma 4.1 | `actual_equilibrium_measure` | Every minimizing probability σ on a nonempty compact, actual rescaled charge λ=Cσ, exact total mass and actual RHilbert squared norm C; potential≥1 on all E; equality at every point of its ambient topological support;≤1440 globally. |
| Proposition 5.1 | `actual_r_strong_capacity` | Every element of the genuine complex RHilbert, every finite family indexed by integers of compact subsets of its absolute-value level sets; exact sum of 4^j C(F_j)≤2881||f||², including empty sets. |

The positive Borel charge of a compact set can be treated either as an ambient measure vanishing on its complement or as a measure on the compact subtype; the two views are proved equivalent by the exact map/comap lemma. For complex measures, the canonical finite domination is the sum of the total variations of the real and imaginary signed measures. Their Radon–Nikodym identities are proved from absolute continuity, hence the genuine density gives the actual charge on every measurable set, not a stipulated density. The double integral is explicitly over those densities with the conjugate density in the outer variable. Compactness and integrability are proved, not assumed beyond the source hypotheses.

The proof of the main theorem uses an equivalent Hilbert-projection and atomic-approximation route. It does not depend on proving every line of the published proof in its original order: all numbered mathematical statements above now have their own actual declarations. The new actual R-kernel modules complement the prior genuine D-space source; the old weaker finite-charge statements remain helper lemmas rather than stand-ins for public measure statements.

## Reproduction

Pinned Lean and mathlib from `lean-toolchain` and `lake-manifest.json`.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build R144
lake env lean audits/R144ActualCheck.lean
lake env lean audits/R144PublicV3Check.lean
```

The two audit files contain expanded check statements (in particular the actual Borel capacity minimum and main extended norm inequality), plus direct declarations and kernel axiom reports. The source is portable and excludes build artifacts. Standard axioms only: propext, Classical.choice, Quot.sound. Axiom reports may use subsets of these.

The public manuscript is the external source of mathematical scope; its PDF or TeX is not redistributed in this package. The proof does not claim an independent peer review or formalization of the excluded multiplier characterization.
