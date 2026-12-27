# PTZ Lean proofs

Lean 4 source organized by paper title. Paper directories marked **Verified** contain independently built, statement-audited Lean proofs of the cited results. Other legacy directories may contain conditional results or auxiliary lemmas and are not claimed to have complete coverage.

The directory names follow the paper titles. The original Lean module names are retained inside each directory so imports are preserved.

| Paper | Lean source |
|---|---|
| Density of Riesz Wavelets | [Verified full v2 source and independent audit](Papers/density-of-riesz-wavelets/) |
| Exact Fourier–Schur realization and failure of noncommutative restriction | [Verified source and audit](Papers/exact-fourier-schur-realization-and-failure-of-noncommutative-restriction/) |
| Endpoint Sobolev Regularity of the Uncentered Hardy–Littlewood Maximal Operator | [Verified three main theorems and audit](Papers/endpoint-sobolev-regularity-of-the-uncentered-hardy-littlewood-maximal-operator/) |
| Cantor Contact and Maximal Functions of BV Data | [Verified source and audit](Papers/cantor-contact-and-maximal-functions-of-bv-data/) |
| Capacity in Drury--Arveson Space | [Verified source and audit](Papers/capacity-in-drury-arveson-space/) |
| Additive Energy on Varieties Without Real Lines | [Verified source and audit](Papers/additive-energy-on-varieties-without-real-lines/) |
| Sharp Constants in the Carbery--Wright Inequality | [Verified source and audit](Papers/sharp-constants-in-the-carbery-wright-inequality/) |
| Endpoint Bounds for Regular Polygon Multipliers | [Verified source and audit](Papers/endpoint-bounds-for-regular-polygon-multipliers/) |
| Aperture Thresholds for Gaussian Heat Square Functions | [Verified source and audit](Papers/aperture-thresholds-for-gaussian-heat-square-functions/) |
| Riesz Transforms in Ball and Cube BMO | [Verified source and audit](Papers/riesz-transforms-in-ball-and-cube-bmo/) |
| Sharp Growth and the Orlicz Endpoint in L\'epingle's Inequality | [Verified source and audit](Papers/sharp-growth-and-the-orlicz-endpoint-in-l-epingle-s-inequality/) |
| The Critical Aperture for Poisson Maximal Functions | [Verified source and audit](Papers/the-critical-aperture-for-poisson-maximal-functions/) |
| Sharp Exponential Concentration on the Boolean Cube | [Verified source and audit](Papers/sharp-exponential-concentration-on-the-boolean-cube/) |
| Dimension-Free Variation and Jumps for Rough Singular Integrals | [Verified source and audit](Papers/dimension-free-variation-and-jumps-for-rough-singular-integrals/) |
| Universal Projection Directions of Upper Box Dimension Zero | [Verified full original v2 and independent audit](Papers/universal-projection-directions-of-upper-box-dimension-zero/) |
| Weak Endpoint Lower Bounds for Higher Riesz Vectors | [Verified source and audit](Papers/weak-endpoint-lower-bounds-for-higher-riesz-vectors/) |
| Centered Maximal Averages of a Box | [Verified source and audit](Papers/centered-maximal-averages-of-a-box/) |
| Gaussian Gabor Phase Retrieval at Critical Density | [Verified source and audit](Papers/gaussian-gabor-phase-retrieval-at-critical-density/) |
| Critical Growth in Orthonormal Strichartz Estimates on the Line | [Verified source and audit](Papers/critical-growth-in-orthonormal-strichartz-estimates-on-the-line/) |
| Supremum Bounds for Weighted Complete Sequences | [Verified source and audit](Papers/supremum-bounds-for-weighted-complete-sequences/) |
| Sharp Rescaling Constants for Rank-One Operators | [Verified source and audit](Papers/sharp-rescaling-constants-for-rank-one-operators/) |
| A sharp density threshold for fractal uncertainty on nonconsecutive porous scales | [Verified source and audit](Papers/a-sharp-density-threshold-for-fractal-uncertainty-on-nonconsecutive-porous-scales/) |
| Simple interpolation in polydisc Hardy spaces | [Verified source and audit](Papers/simple-interpolation-in-polydisc-hardy-spaces/) |
| Positive spectral divergence of convex Wigner cutoffs in high dimension | [Verified source and audit](Papers/positive-spectral-divergence-of-convex-wigner-cutoffs-in-high-dimension/) |
| Branching degrees in the Gilbert--Steiner problem | [Verified source and audit](Papers/branching-degrees-in-the-gilbert-steiner-problem/) |

| Sharp Cardinality Bounds for Directional Maximal Operators | [Verified three main theorems and audit](Papers/sharp-cardinality-bounds-for-directional-maximal-operators/) |

| Divergent Logarithmic Corrections and Two-Generator Ideals in H∞ | [Verified source and submission reconciliation](Papers/divergent-logarithmic-corrections-and-two-generator-ideals-in-h-infinity/) |

| A dimension-free John–Nirenberg inequality for cubes | [Verified dedicated repository and audit](Papers/a-dimension-free-john-nirenberg-inequality-for-cubes/) |

| Sharp dimension dependence of the John–Nirenberg inequality on Euclidean balls | [Verified dedicated repository and audit](Papers/sharp-dimension-dependence-of-the-john-nirenberg-inequality-on-euclidean-balls/) |

| Directional Maximal Operators in Higher Dimensions: A Counterexample and a Characterization | [Verified standalone source and audit](Papers/directional-maximal-operators-in-higher-dimensions/) |

| A square-root lower bound for centered cubes from finite product grids | [Verified standalone source and audit](Papers/a-square-root-lower-bound-for-centered-cubes-from-finite-product-grids/) |

| The sign of the fourth variation of Wolff's boundary entropy | [Verified source and independent fresh kernel audit](Papers/the-sign-of-the-fourth-variation-of-wolffs-boundary-entropy/) |

| A uniform upper bound for acute sets | [Verified full original v1 and independent cold audit](Papers/a-uniform-upper-bound-for-acute-sets/) |

| An Improved Logarithmic Condition for Almost Everywhere Convergence of Planar Spherical Fourier Integrals | [Verified full original v1 and independent cold audit](Papers/an-improved-logarithmic-condition-for-almost-everywhere-convergence-of-planar-spherical-fourier-integrals/) |

| Parabolic Hausdorff dimension of caloric measure | [Verified full original v1 and independent fresh kernel audit](Papers/parabolic-hausdorff-dimension-of-caloric-measure/) |

## Verified release — 2026-12-25

The entries marked Verified source and audit each have individually pinned Lean/Mathlib dependencies, per-file SHA-256 manifests, and independent build and axiom-audit records. Follow the reproduction command in the paper directory. Verification covers the actual original mathematical claims described in each audit, not external peer review.
