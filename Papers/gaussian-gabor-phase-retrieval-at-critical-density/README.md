# R366: Gaussian Gabor Phase Retrieval at Critical Density

**Full verified actual mathematical closure** of Peng–Tang–Zheng, approved manuscript Version 5.
Source manuscript SHA256: 9b196349147bbcfaff08b7c95d0a8d7236ab190c77d61ea3bea442950ed3518a. This is a Lean source package; the manuscript was not edited.

Main theorem: `R366.paper_main_lattice_points` proves the literal Theorem 1.1 on the set of actual lattice points of every full-rank planar lattice basis, at all covolumes. The integer-index version `R366.paper_main_theorem` is also verified; the proved `actualPlanarLatticeEquiv` is a bijection, so the dominance sum is exactly over actual lattice points. A matrix with nonzero determinant parameterizes an arbitrary full-rank planar lattice; both determinant signs are handled. The normalized window is exactly 2^(1/4) exp(-π t²), with real Hilbert-space line `Lp ℂ 2 volume`, not a surrogate or coefficient model. Lean inner products are conjugate-linear in the first argument, opposite the paper, which leaves all magnitudes unchanged.

## Numbered theorem and lemmas (exact audit)
| Approved manuscript | Actual Lean theorem | Scope |
|---|---|---|
| Theorem 1.1, all three regimes | `R366.paper_main_lattice_points` | Arbitrary actual full-rank lattice; covolume absolute determinant; zero/unique/nonzero/dominant condition; all complex L² competitors; exact topology and both orientations. |
| Lemma 2.1 | `R366.frame_generic_unique_Gdelta` | Any countable sample index and complete complex Hilbert space, bounded continuous linear map into ℓ², bounded below; Gδ. Proved alternatively by Riesz and Banach–Alaoglu. |
| Lemma 3.1 | `R366.gaussianZakC_comparable`, `gaussian_series_eq` | Actual Gaussian Zak factor on closed unit square, all nonzero C and Re γ>0; positive exact distance comparability to (1/2,1/2). |
| Lemma 4.1 | `R366.toroidal_abel_boundary` | Every actual weighted torus L² function; genuine Fourier coefficients, absolutely summable positive-time heat series, t↓0 Abel boundary, no ℓ¹ assumption. |

## Mathematical routes
- Critical: actual Hilbert Zak unitary via Fourier basis and integer interval partition; canonical Gaussian theta from locally uniform Jacobi product; exact simple zero and weighted range; actual heat kernel and boundary; finite coefficient phase modifications; topology. Actual chirp and Zak quarter-turn unitary from the exact Gaussian Poisson identity implement full SL₂ covariance.
- Above critical: actual nonzero L² theta-weighted summable sequence of modulated Gaussian atoms with all lattice samples zero, through the genuine Gaussian scalar products. No assumed Fock interpolation or unformalized null-vector hypothesis.
- Below critical: actual entire Bargmann integral, Hilbert injectivity and exact sample magnitudes, canonical theta growth uniqueness, Cauchy derivative normal-family compactness, weighted supremum sampling and polynomial-growth receiver. Dense Gaussian monomial spans (all Gaussian moments and actual Bargmann injectivity), full polynomial phase uniqueness on the lattice with arbitrary entire competitors, dense normalized coherent Gaussian spans, actual exponential perturbations with real-valued factors on the lattice. Generic Gδ by weak compactness of bounded competitor sets and finite cross-coordinate witnesses. Dense Gδ yields meagre complement. A genuine weighted planar L² sampling energy theorem is additionally proved; no general external Fock sampling, interpolation, Wellershoff, or ABSW theorem is assumed.

## Reproduction
Lean 4.20.0 and mathlib v4.20.0, exact git revisions in lake-manifest.json. From repository root: `lake exe cache get`; `lake build`; `lake env lean AuditR366Full.lean`. The alternative `verify-serial.sh` builds only the listed Lean modules in dependency order, then prints the audit, with no repeated dependency builds. Run on a clean checkout with cached mathlib or allow cache download.

There are 57 actual source modules plus the umbrella; no custom axioms, sorry, admit, or hidden conditional main theorem. See `AXIOMS.log` for standard-only dependency audit and precise statement types. Source-only package; no olean artifacts.

## Independent verification
On 2026-12-26, a separate clean source-only replay of all 58 listed modules, using the pinned Mathlib dependency cache, completed with exit code 0. All 46 printed theorem dependencies are the standard Lean axioms only. Source manuscript and exact numbered statements were reconciled. See ROOT-CLEAN-REPLAY.log. This is an independent rebuild of the source, not external peer review.
