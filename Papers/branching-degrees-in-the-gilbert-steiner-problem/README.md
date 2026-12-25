# Branching degrees in the Gilbert–Steiner problem: Lean 4 development

**Scope: both main results of the specified manuscript version, Theorems 1.1 and 1.2, are proved unconditionally in Lean 4.** This development
represents the actual finite geometric network optimization in the paper, not an
abstract predicate called “optimal.” Bounds proved for every optimal network do
not imply existence of a network attaining a matching lower bound.

The audited target manuscript is **Version 3**, `main.tex` SHA-256 `24eacf89293ba55518aa422b3c2bfcb2a07f29e47ea68e429b22c823b059ad19`. Version 2 (`1e9e1d530760119df32ba38b690add6b763db3eb58947f8c6bed10c200fd361e`) has byte-identical mathematical statements and proofs. The hashes below cover each complete theorem environment (no trailing newline):

- Theorem 1.1, identical V2/V3 theorem environment: `f319c988d183eea13dc27e4856e0e023eccc4c6ff1c17ed3aba806db80cd46c3`
- Theorem 1.2, identical V2/V3 theorem environment: `b1307688ca6326073cdbf5cf76976d55c7efd559c85c857a9f0d7fc112e9ef25`

Lean 4.20.0; the committed manifest pins mathlib to
`c211948581bde9846a99e32d97a03f0d5307c31e`. Use a working elan/Lake installation:

```sh
lake exe cache get
sh verify.sh
```

`Audit.lean` uses only standard Lean commands and prints the transitive axioms of the
principal declarations. The self-contained `ScopeAuditStandalone.lean` additionally typechecks the theorem against independent reference statements with ordinary Lean; no proprietary tool is required. The standalone audit requires no optional extension. The displayed audit record is not a claim of external peer review.

| Paper statement | Lean declaration(s) | Status and scope |
| --- | --- | --- |
| Finite competitors and global optimality | `GS.Network`, `Network.boundary`, `Network.cost`, `Network.IsOptimal` | Geometric simple oriented edges with strictly positive real masses; comparison is with **every** finite network with the identical signed atomic boundary. |
| Vertex splitting, (2.1) | `Network.split_test`, `Network.split_weighted`, `Network.balance_vector` | Proved via actual perturbed feasible graphs, an exact boundary identity and a one-sided directional derivative. |
| Proposition 2.2, unrestricted | `Network.degree_upper`, `GS.block_constant` | Proved for every vertex, every optimum, every positive dimension and 1/2 < p < 1. The constants L and C agree with the manuscript. |
| Proposition 2.2, restrictions on outgoing masses | `Network.outgoing_count_limits`, `GS.restricted_star_count_upper`, `GS.restricted_source_upper` | Explicit min of occupied residue classes, H and 1+ceil(log₂ R); the source statement proves that no edge points into the sole source of an optimal network. |
| Theorem 1.1, unrestricted upper | `GS.unrestricted_fixed_upper` | Proved with one C(p) for all d≥2 and every vertex of an actual optimum. |
| Theorem 1.1, full uniform restricted upper | `GS.uniform_restricted_upper` | The bound C(p) d^(1/(2(1−p))) min(H,1+log R,log d) holds for all d≥2 for both the central outgoing count and the sole-source degree. H and R can be finite or unlimited, independently; the constant does not depend on either. |
| Lemma 2.1, star sufficiency and all-competitor calibration | `GS.global_calibration`, `GS.sourceStar_optimal`, `GS.centralStar_optimal` | Proved for every finite geometric competitor with the prescribed atomic boundary; strict concavity removes signed circulations at fixed graph geometry and cuts recover unsplit unit flows on the resulting independent support. Constructs actual globally optimal free and source stars under the stated subset and balance tests. |
| Multiscale axial construction | `GS.power_strong_concavity`, `GS.axial_step`, `GS.Levels.dyadic_first_gap` | Strict quantitative concavity on [0,2], diminishing increments, and both dyadic gaps, including the squared-energy version `GS.Levels.second_gap`. The completed network proof is in `GS.Multiscale.feasible_ladders`. |
| Lemma 3.2, deterministic signed-sum estimate | `GS.Levels.transverse_receiver` | Full choice of the dimension-independent s₀,b in Lemma 3.2 is proved by `GS.Levels.uniform_transverse`. Signed-sum hypotheses are realized by actual Euclidean frames in `GS.Signs.level_frames`. |
| Finite random matrix construction ingredients | `GS.Signs.linear_mgf`, `GS.Signs.sign_matrix_chi` | Exact chi-square upper-tail counting bound on the full set of q×k Rademacher matrices, by a finite sign MGF, Gaussian integration and Chernoff optimization. |
| Actual equiangular lower construction | `GS.dimension_many_equal_sinks` | In every ambient dimension d≥2 and 1/2<p<1, an actual globally optimal equal-mass free star has d sinks, hence free degree d+1. This is a linear lower benchmark; the separate multiscale and joint constructions below are stronger. |
| Theorem 1.1, exact fixed-exponent equal-mass order | `GS.EqualLadder.equal_fixed_order` | **Unconditional, both sides.** For each fixed 1/2<p<1 and all sufficiently large dimensions d, an actual globally optimal equal-mass free-center star realizes ≥c(p) d^(1/(2(1−p))) sinks; every such star has ≤C(p) d^(1/(2(1−p))) sinks. The construction tests every subset, including complement, singleton and empty cases, and compares with every finite competitor. This is the H=R=1 special case. See the following row for arbitrary weights. |
| **Theorem 1.1, all fixed-exponent bounds and maxima** | `GS.actual_fixed_exponent`, `GS.theorem_1_1` | **Proved, including the matching logarithmic gain.** Fixed p, all sufficiently large ambient dimensions, uniform constants for all finite or unlimited H,R. Unrestricted branch degree, free-center degree and source degree have order D log d; restricted free-center outgoing count and source degree have order D min(H,1+log R,log d). Every maximum is attained by an actual globally optimal network; upper bounds apply to all competing degrees. |
| Theorem 1.2, reduction and opening of cap argument | `GS.equal_mass_reduction`, `GS.single_omission`, `GS.centered_geometry` | The actual equal-mass optimum yields balance and all the unit-vector subset inequalities. Removing an index gives the latitude bound and the exact total centered quadratic energy. |
| Theorem 1.2, fixed-dimension uniform finiteness | `GS.equal_mass_log_bound`, `GS.equal_mass_counts_uniformly_bounded` | Proved for all actual equal-mass optimal star counts and all 1/2 < p < 1, uniformly: log n ≤ 1+d². This deterministic complement-and-coordinate argument is not sharp in d. |
| Theorem 1.2, existence and attainment | `GS.pair_realized`, `GS.attained_maxima` | Two equal sinks are attained at a genuine globally optimal free star for every d≥2 and every p in (0,1). For d≥2 both the greatest N(d,p) and its p-supremum over (1/2,1) are attained finite integers. No sharp growth estimate is inferred. |
| **Theorem 1.2, actual sharp joint limit, all sequences** | `GS.theorem_1_2` | **Both directions.** For every sequence of dimensions tending to infinity and exponents tending to one from below, the ratio (N^(2a)−1)/(ad) tends to exactly 1, where a=1−p and N is the attained equal-mass star maximum (not an assumed optimizer). |
| Theorem 1.2, finite-product regime | `GS.theorem_1_2` | If ad→c≥0, then (log N)/d tends to log(1+c)/(2c) for c>0 and 1/2 at c=0. There is no positive lower bound on a or condition that d grow at any prescribed rate. |
| Theorem 1.2, optimization over p | `GS.theorem_1_2` | For each integer d≥2 the supremum over 1/2<p<1 is attained; the logarithm of that supremum divided by d tends to 1/2. |
| Consequence following Theorem 1.2 | `GS.unrestricted_branch_exponential_lower` | For every ε>0 and every sufficiently large d, some exponent p and an actual optimal geometric network realize a branch degree ≥ exp((1/2−ε)d). Finiteness of a dimension-only bound for arbitrary unequal masses is **not** claimed. |

### Proof map for the sharp limit

* `JointUpperGaussian` through `JointUpperRate`: a random projection applied to the subset inequalities of the actual equal-mass optimizer yields the upper bound with leading constant one.
* `JointLowerThreshold`, `JointLowerReceiver` and `JointLowerSize`: compute the subset budget, reduce to signed sums and justify the even target cardinality. Rounding is controlled uniformly along the whole joint limit.
* `JointLowerPair`, `JointLowerExpurgation`, `JointLowerEmpirical`, `JointLowerFiniteConstruction`: the formal proof uses **normalized sign vectors** instead of the manuscript’s spherical samples in the lower construction. Slightly more columns are sampled than needed; bad pairs are deleted and the remaining columns are restricted to exactly half the target antipodal count. All subset estimates and the empirical bound hold on the **same** finite matrix. Omitting the deletion would not give the sharp constant from a naive pair union bound.
* `JointLowerSmall`, `JointLowerBudgetSize`, `JointLowerBudgetNet` and the sparse budget: verify the finitely small, sparse and dense ranges, with slack for every fixed target fraction strictly below one. The proof invokes the actual geometric calibration against **all finite competitors**.
* `JointRates`, `NearRadius`, `JointAssemble` and `JointSequenceScope`: prove the logarithmic limits including the zero-product case, optimize over exponents, and remove any restrictions on finitely many initial terms of either sequence.

The formal construction and the paper need not use identical random samples; the two headline theorems have the same hypotheses, notions of optimality, and conclusions. The release covers these two statements and the separately numbered cross-polytope corollary and literal spherical empirical lemma. The proof may use different rigorous intermediate methods than the manuscript. This does not assert external peer review or a separate declaration for every intermediate display.

## Additional numbered corollary

The canonical cross-polytope star criterion (Corollary 4.1) is verified by `GS.JointLower.crossNetwork_optimal_iff`, together with actual star structure and degree `crossNetwork_is_star` and `crossNetwork_degree`. Both directions hold for every orthonormal basis, q=d−1≥3 and 1/2<p<1. Run `lake env lean AuditCross.lean`. The main lower proof uses an independently verified Rademacher sampling and expurgation construction; the manuscript’s literal spherical-sampling auxiliary estimate is also independently formalized in `GS.SphericalEmpirical.empirical_antipodal_sphere_limit` (Lemma 4.2). It quantifies over genuine independent normalized Euclidean surface samples, the antipodal family, all unit directions and all thresholds |b|≤B simultaneously. The probability tends to one under the original superpolynomial sample-size hypothesis. Run `lake env lean SphereAudit.lean`.

Authors: Yibo Peng, Haotian Tang, Zhihao Zheng (Beijing Normal University).

## Independent verification

A clean build of the complete main source passed 6906 jobs; the four cross-polytope modules and five literal spherical empirical modules were independently compiled against this audited base (6915 final build jobs). The 58 selected principal axiom checks, 14 reference-statement checks, 3 cross-polytope checks, and 38 spherical empirical checks all passed using only the standard Lean axioms.

For file integrity run `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`).
