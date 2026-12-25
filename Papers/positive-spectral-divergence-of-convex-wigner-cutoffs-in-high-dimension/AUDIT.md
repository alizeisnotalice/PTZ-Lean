# Theorem-to-source audit

The manuscript's displayed Theorem 1.1 is a statement about an actual
signed Wigner quadratic integral on normalized Schwartz functions, not an
absolute integral, a discrete surrogate, or a Gaussian model assumed a priori.
The audit examples in `audit/PaperStatement.lean` type-check against all four
conclusions without hypotheses other than the displayed parameter constraints.
They spell out the Fourier kernel and both Euclidean phase-space projections.

| Mathematical step | Source modules | What is actually proved |
|---|---|---|
| Kernel for translated and modulated Gaussians | Wigner, Hermitian, PacketBounds, Expansion | Complex Fourier integral on Euclidean Lebesgue space, phase, all-input Hermitian symmetry and exact equality to the complex integral, signed fringes and diagonal; full finite sums, not diagonal truncation. |
| Physical packing | Geometry, CapVolume, CapRate, GridParameters, SphereGrid, Frames, Physical, PhysicalFrames, FringeCaps | Explicit separated directions at each radius, two grids, full phase-dimensional volume lower bound, pointwise negative response. |
| Selection and interference | SignSelection, Deletion, Rademacher, CapDeletion, GroupBound, SignedNumerator, Mass | Deterministic identities summing all sign choices, disjoint regions, exact mass mean; a state and matching convex body are selected jointly. |
| Analytic perturbation | Smoothing, Hessian, SmoothLimit, AnalyticReplacement | Explicit exponential defining functions; eventual inner ball, outer ball, nonzero differential on the zero level, strictly positive Hessian, convergence of signed integrals via a.e. indicator convergence and dominated convergence. |
| Genuine Schwartz state | UniformKernel, CompactSchwartz, Truncate, Normalize | Uniform integrable Gaussian majorants; smooth compact truncations; convergence on actual bodies; mass normalization inside mathlib’s Schwartz space. |
| Global gain | Rate, Assembly, Main | Finite grids exist for every sufficiently large real R, not a subsequence. For k=2d−1, R₀=2000(k+1); the fixed strictly positive constant is in `rateC`. |
| Volume reformulation | VolumeLoss | Both ball inclusions and real Haar volume scaling; attained critical power and explicit failure of each smaller power for all positive proposed constants. |

**Geometry.** Phase space is Euclidean space indexed by Fin d ⊕ Fin d (two
orthogonal copies of real d-space), with its Lebesgue volume. Each output
contains a positive-radius closed ball and hence is full dimensional.
For E={F≤0}, the regular real-analytic defining function and tangent Hessian
positivity are the differential defining-function criterion for strictly
positive principal curvatures: the outward second fundamental form is the
tangent Hessian divided by the positive gradient norm. The certificate proves
this criterion, not an assertion about eigenvalues attached to an opaque
curvature predicate.

**Spectral interpretation.** The signed **quadratic-form** conclusion is what
Theorem 1.1 states. In the manuscript introduction it is interpreted via the
standard Weyl identity and Rayleigh variational principle. This package
does not separately construct an operator-valued Weyl calculus or reprove a
spectral theorem for Hilbert–Schmidt operators. Neither of those statements
is an input to the geometric or quadratic-form results. Outputs are
counterexamples for every sufficiently large R in every integer d≥4;
optimal upper growth is not claimed.

**Trust and independent reproduction.** In the recorded clean build the
project was copied to an empty build directory with no R506 object files;
only pinned third-party Lean/mathlib dependencies and their cache were reused.
The expanded statement and transitive axiom checks ran after compilation.
The only permitted axiom names in the transitive audit are propext,
Classical.choice, and Quot.sound. Diagnostic texts and exact source digests
are supplied under `audit/` and in `SHA256SUMS`.
