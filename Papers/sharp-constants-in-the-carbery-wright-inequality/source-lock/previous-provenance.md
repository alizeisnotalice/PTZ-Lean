# R193 v5 formalization: provenance and exact original theorem correspondence

Original manuscript (unchanged): `~/Desktop/PTZ 论文/R193/Version 5/main.tex`,
Theorem 1.1 (lines 85–99; theorem numbering by section).
The theorem quantifies **every** integer k≥1, real r>0, u>0,
actual finite-dimensional real affine domain, scalar or real Banach-valued
polynomial of total degree **at most** k, and 0<N_r<∞ where
N_r=(∫||P||^r dμ)^(1/r). The two measure classes are all log-concave
probabilities and normalized volume on all convex bodies in fixed n≥1.
The coefficient is 2^(2−1/k)m_(kr)^(1/(kr)) for k≥2 and
max(1,2m_r^(1/r)) for k=1. m is the genuine exponential or simplex
moment specified in the manuscript.

## Fully proved subranges (not the entire Theorem 1.1)

- `actual_logconcave_scalar_affine_upper` and
  `actual_logconcave_scalar_affine_isLeast`: exactly k=1, all actual
  finite real coordinate dimensions, all compact-set log-concave
  probabilities, every genuine scalar polynomial of degree ≤1, all r,u
  positive, integrability of |P|^r and positive N_r. Both directions of
  scalar optimality at max(1,2 m_r^(1/r)). No requirement of nonconstant
  affine map or nonatomic pushforward.
- `actual_body_scalar_affine_upper` and
  `actual_body_scalar_affine_isLeast`: exactly the other k=1 scalar
  branch, all dimensions n≥1; all actual normalized full-dimensional
  convex bodies, every genuine scalar polynomial of degree ≤1, same
  r,u/integrability/positive norm premises. Both directions of the
  exact max(1,2m_r^(1/r)) coefficient. No added assumption.
- `actual_polynomial_body_one_upper`, `actual_body_one_isLeast`:
  n=1 uniform convex-body class, all k≥1 and r,u>0, arbitrary real
  Banach-valued polynomials (complete normed space), true degree bound
  and integrable moment. The scalar class attains the least constant.
- `actual_exponential_coord_upper`: all k≥1 and r,u>0, arbitrary true
  real Banach polynomial on the exponential coordinate probability law,
  not all log-concave probabilities.
- The all-n scalar optimality **necessity** in both measure classes is
  unconditional at every k,r. The corresponding general upper bounds
  still depend on explicit geometric dilation premises.
- Real affine-space statements use finite real coordinates and actual
  finitely supported multi-index coefficients, not a hypothetical
  scalar norm model. Arbitrary affine-coordinate presentation
  invariance has not been given a separate theorem.

## Source and license for foundational PL/BM

The proof port in R193/ActualPrekopaLeindler.lean carries the
Apache-2.0 copyright / attribution header from the external primary source
(Copyright 2026 Anthropic, PBC, Abdulrahman Diaa; source credits
anthropics/formal-math commit 6bb031d7). Exact public source
CSLib Frontier commit 57deffba5aa1438aa6968467c097315681bf5033,
`CslibFrontier/Foundations/Probability/Gaussian/LipschitzConcentration.lean`,
section PrekopaLeindler; companion
`CslibFrontier/Foundations/Analysis/Convex/BrunnMinkowski.lean`
(Copyright 2026 Abdulrahman Diaa).
License: https://www.apache.org/licenses/LICENSE-2.0 .
Provenance URL:
https://github.com/cslib-community/cslib-frontier/tree/57deffba5aa1438aa6968467c097315681bf5033
The mathematical normalization/layercake induction is existing work, not
a novelty claim. The local proof was ported to the pinned old Mathlib,
including direct finite-ENNReal toReal layercake, old APIs and independent
actual normalized-volume/small-ball transfers. No external Lean package
or unverified axiom was imported; no externally obtained executable was run.
External source used Lean v4.38.0-rc2; this project remains v4.20.0.

## Exact build dependencies

Lean v4.20.0, arm64-apple-darwin23.6.0, commit 77cfc4d1a4f6.
Mathlib rev c211948581bde9846a99e32d97a03f0d5307c31e (v4.20.0).
All revisions from the actual lane's `lake-manifest.json`:
- mathlib: c211948581bde9846a99e32d97a03f0d5307c31e
- plausible: 2ac43674e92a695e96caac19f4002b25434636da
- LeanSearchClient: 6c62474116f525d2814f0157bb468bf3a4f9f120
- importGraph: a11bcb5238149ae5d8a0aa5e2f8eddf8a3a9b27d
- proofwidgets: 21e6a0522cd2ae6cf88e9da99a1dd010408ab306
- aesop: ddfca7829bf8aa4083cdf9633935dddbb28b7b2a
- Qq: 2865ea099ab1dd8d6fc93381d77a4ac87a85527a
- batteries: 7a0d63fbf8fd350e891868a06d9927efa545ac1e
- Cli: f9e25dcbed001489c53bceeb1f1d50bbaf7451d4

Actual package configuration is `lakefile.toml`; toolchain is
`lean-toolchain`. The pinned dependencies are read-only shared
packages; all built artifacts and source edits are isolated to lane-A.
Reproduction: `lake build R193`, then
`lake env lean audits/R193ActualCheck.lean`, then
`shasum -a 256 -c audits/R193-sha256.txt`.
The original source archive/manuscripts, initial independent audit
workspace, and main Git repository have not been modified.

The last fully frozen 98 theorem axiom checks involve only
propext, Classical.choice, Quot.sound. These checks do not transform
explicit missing geometric hypotheses into unconditional theorems.

## 2026-12-25 localization addition
The licensed PL port also enables the independent actual functional PL
for any compact-set log-concave law and preservation by affine nonnegative
weighting. Compact states use Mathlib's actual Banach--Alaoglu and Riesz
representation. The independent two-objective argument derives
`actual_compact_logConcave_line_localization`: both closed-set masses
increase, and the actual extremal measure is concentrated a.e. on an
affine line or point. This is an unconditional genuine geometric bridge
toward Theorem 1.1, but does not yet prove one-dimensional arbitrary
log-concave dilation, log-affine extremizers, or positive-concavity
needle localization. No new dependencies or outside code were added.

## 2026-12-25 all-dimensional Banach-affine branch
`actual_logconcave_Banach_affine_upper` now proves the full k=1
log-concave branch of manuscript Theorem 1.1, including arbitrary real
Banach targets and arbitrary true finite-coordinate log-concave probability
laws, every r>0 and u>0 satisfying precisely the actual integrability and
positive moment hypotheses. Compact source and receiver approximants,
actual normalized convex restrictions, line localization, and scalar
affine comparison give this without any missing theorem assumption.
It does not include the k>=2 or positive-s uniform-body Banach portions.

## 2026-12-25 regular-density one-dimensional dilation
Independent Lean proof following the classical monotone/central-component
and rearrangement approach of Bobkov--Nazarov, *Sharp dilation-type
inequalities with fixed parameter of convexity*, Zap. Nauchn. Sem. POMI
351 (2007), 54--90, sections 4--5:
https://www.mathnet.ru/links/53e8fdbe15eaead248bee7f634c95b0d/znsl26.pdf .
The implemented central clipped-density derivation avoids an assumed
rearrangement theorem and handles flat levels explicitly. No source code
imported or new logical axiom. Exact actual theorem
`actual_logConcave_density_dilation_compact`. Generalized-inverse level
identity and every density comparison are kernel-proved. This remains a
continuous-density one-dimensional bridge, not full arbitrary-law
Fradelizi theorem.

## 2026-12-25 complete log-concave half of Theorem 1.1
`ActualLocalizedSmoothing` constructs actual normalized tent convolution
and proves its functional PL and exact compact-tube mass preservation.
`ActualFullLogConcaveGeometry` now establishes `actual_FradeliziExpBridge`
without a premise, and proves the entire log-concave upper and sharpness
parts of Theorem 1.1 for every k>=1, r,u>0, finite dimension and real
Banach target, all actual log-concave probability laws under precisely
the original moment assumptions. No imported theorem of localization
or dilation, no new axioms, no extra positive-density or compact-support
hypothesis. The positive-concavity normalized convex-body branch is
still incomplete in n>=2 except scalar affine. This only upgrades the
log-concave half of the manuscript, not all of R193.

## 2026-12-25 positive-power line localization
The true positive-concavity class and exact normalized convex restrictions
are kernel-proved. Compact maximizer and independent two-coordinate
antipodal median bisection are proved from affine-projection atomlessness,
dominated convergence and the intermediate-value theorem. The true
complementary convex cuts preserve the same σ and both mass constraints,
with exact barycenter mean and strict squared energy comparison.
`actual_compact_powerConcave_line_localization` therefore proves actual
line/point localization with σ unchanged. This closes the positive-s
higher-dimensional localizer, not the positive-s one-dimensional density
and dilation needed to finish the uniform-volume branch.

## 2026-12-25 complete positive-concavity / fixed-dimension branch
ActualPowerNeedleDensity through ActualFullBodyGeometry constitute
an independent explicit positive-σ needle proof. No external geometric
claim is imported or postulated. The one-dimensional additive-set
lemma reused from the earlier Apache 2.0 attributed PL port is the only
source-code reuse in the new positive-BBL file. Every new bridge uses
true normalized restriction/point-free affine distribution/density,
positive level sets, genuine measure and limits. The earlier
FradeliziBodyBridge premise is now discharged by actual_FradeliziBodyBridge.
The final Theorem 1.1 package consists of:
- actual_logConcave_polynomial_upper_unconditional (all n,k,r,u and Banach);
- actual_polynomial_body_upper_unconditional (all n≥1,k,r,u and Banach);
- actual_logConcave_polynomial_isLeast and
  actual_fixed_dimension_isLeast_unconditional (actual scalar optimality);
- actual_logConcave_Banach_isLeast and actual_body_Banach_isLeast (joint
  arbitrary real Banach class optimality; scalar members suffice);
- actual_theorem_1_1 (all four exact class minima);
- actual_logConcave_constant_formula (exact coefficient in the abstract,
  including k=1). ActualLaw proves the true model moments and
  ActualGeometry proves the true simplex marginal; finite support
  coordinate polynomial definitions and actual integrals are expanded
  independently in audits/R193ActualCheck.lean.

Theorem 1.1 exact quantifiers and the true polynomial tail input in §2
are fully covered. The sharp constant is the written piecewise formula;
the no-max Gamma expression for the log-concave class is checked
separately. The general ambient arbitrary-Borel-set dilation theorem
itself is outside the manuscript's asserted theorem and not claimed.
