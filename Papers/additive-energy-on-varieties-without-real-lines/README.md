# R163 Version 10: complete source-numbered Lean formalization
Source manuscript: R163 Version 10, main.tex SHA-256
587ef69a43afc034b4b5e03d7959ae8781acb8f46ac4d0e4695a5b9e75204b83.
The source manuscript is not part of this standalone distribution.

## Exact source scope
The four numbered assertions in V10 are all formalized without an extra
geometric, analytic, or conclusion-as-premise assumption. The main
theorem has two inequalities, hence five source-facing theorem
declarations are identified below. The projection, set-theoretic
defining equations, sharp affine translation-intersection degree, exact
partition wall degree, normalized projective classes, and sphere /
paraboloid examples are also actual kernel-checked results.

* Theorem 1.1 power-loss clause:
  `R163.Actual.R163_V10_theorem_1_1_eps`. For arbitrary n,k and epsilon>0,
  there exist C>0,L>=0, before B>=1, actual complex variety and finite real
  input. The exponent is a_k+epsilon. Covers empty A too; the manuscript
  requires |A|>=1. The geometric degree is the source's total projective
  degree, not an assumption on finite affine fibers.
* Theorem 1.1 logarithmic clause:
  `R163.Actual.R163_V10_theorem_1_1_log`. All n,k,B with k>=3,B>=1;
  there exist C,L before the actual variety and input. Same a_k and
  log(2+N), no epsilon-loss.
* Translation intersection lemma (source label trans-int):
  `R163.Actual.paper_R163_translation_intersection`. For actual irreducible
  V of positive dimension k+1, real point, excluded real affine lines,
  arbitrary nonzero real t: complexDimension(W)+1<=k+1 and actual total
  projective degree budget of W<=B^2, with all component dimensions<=k.
  Empty intersections allowed. Equivalent to source dimension <= k−1
  with the manuscript's dimension notation. Full nonproper affine
  Bézout is proved as `actual_affine_Bezout_full`, not assumed.
* Union lemma (source label union):
  `R163.addEnergy_union_rpow_le` is the exact fourth-root triangle
  inequality for arbitrary finite real sets (indeed abelian groups);
  `R163.addEnergy_union_le` is the derived 8-bound.
* Crossing proposition (source label cross):
  `R163.Actual.paper_R163_crossing_proposition`. For every original
  irreducible V, dimension k>=2, one actual real-coefficient finite
  normalization onto C^k with true all-fiber bound <=B works for every
  D>=1 and real q of degree <=D (in particular D>=4B and q nonzero as in
  source). For any finite disjoint actual cells with distinct actual
  connected-component labels and containing points in the indicated
  real varieties, and K=C_n B^n D^(k−1), C_n=5^n+2n8^n, the exact energy
  inequality holds, even replacing source N=|A| by smaller |Y|.
  `actual_projective_crossing_full` supplies the actual label bound;
  the two Cauchy-Schwarz counts in `R163.addEnergy_partition_cross_bound`
  provide the exact energy formula. No assumption of that crossing
  count is used in the source-facing proposition.

## Authentic objects and geometric convention
`ProjectiveNormalized` represents each nonzero homogeneous scalar class
by its unique first-nonzero-coordinate normalized vector; existence and
uniqueness proved. `actualProjectiveClosure` uses all genuine homogeneous
polynomials vanishing on embedded affine points [1:x].
`ProjectiveDegreeLE V d B` is the actual number of distinct projective
points of complementary hyperplane sections, on a nonempty principal
Zariski-open set of section matrices, bounded by B. This is exactly the
standard generic-section convention (no claimed Hilbert-polynomial
definition equivalence). `ProjectiveVarietyBudget` uses a finite actual
irreducible algebraic cover, dimensions by coordinate-ring Krull
dimension, and sum of degree budgets <=B. Taking actual irreducible
components gives the source input, and allowing redundant cover
strengthens results. Real points are genuine real tuples embedded in
complex Euclidean space. Energies count actual additive quadruples.
The real-coordinate projection and its complex-linear extension are
compatible. The source applications are actual complex prime sphere
and elliptic paraboloid loci: degree upper 2 and lower >1 (n>=1 in the
dimension parameter), true dimension n in ambient n+1, and real line
exclusion. Direct epsilon and k>=3 log applications are audited.

## Sharp auxiliary proofs
* `actual_projective_exact_projection`: onto C^k, each genuine complex
  fiber finite and has <=B distinct points; `actual_projective_lowDegree_equations`:
  true common zero set V with equations degree<=B. Translation degree
  is preserved by the actual section-parameter shear.
* True projective generic degree is related to actual complex generic
  and special finite affine sections: constructible Chevalley gates,
  complex point realization, genuine projective centers, pure proper
  cuts and affine finite-section specialization. Exact product degree
  follows from regular block section, compact projective closure and
  noncollision of true secants. Arbitrary linear cuts preserve total
  degree including excess-dimensional components. The diagonal of the
  product proves affine Bézout `actual_affine_Bezout_full`.
* Prime hypersurface degree<=total polynomial degree by real finite
  normalization and true complex rank-one fiber. Arbitrary proper
  polynomial cut degree<=B deg(F) by factorization and affine Bézout.
  `actual_projective_partition_wall_degree_full` gives exactly BD and
  dimension <=k−1 for the actual partition wall.
* Crossing: first use actual projective normalization to obtain a
  nonzero polynomial F of degree <= B² annihilating the actual projected
  translated intersection (the Sylvester projection bound). For D<=B²
  all possible label pairs are bounded by the components of the single
  combined polynomial q(x)q(x−v) complement, <=(4D+1)^k.
  For D>B² a direct, finite-witness proof on F=0 gives
  <=2k E (8D)^(k−1), E=deg F. Each original witness survives on one
  smooth, nearby polynomial level of degree <=2E, with a high-degree
  coercive objective positive in the actual same combined-cut component.
  Small linear tilts retain positivity and coercivity on each true
  component. A polynomial parameter gate makes the gradient-zero
  system finite, and a later generic level avoids every complex critical
  value. A second genuine polynomial-map gate makes the Lagrange
  incidence fiber finite. Constrained maxima exist by compactness on
  the closed level, and actual strict Fréchet polynomial derivatives
  give the Lagrange system. Each nonzero gradient pivot has mixed-degree
  count <=2E(8D)^(k−1), from one degree<=2E constraint and k−1
  determinant minors degree<=8D. A finite nonzero-pivot fragment of
  every irreducible component is a singleton, so excess components
  on the pivot-zero set do not inflate the count. Taking k pivots
  and selecting distinct label witnesses proves the stated bound.
  The general Barone--Basu theorem on arbitrary semialgebraic
  varieties (an external cited theorem) is not formalized in its
  generality; this independent proof establishes exactly the needed
  source label conclusion. It does not claim the same constant bounds
  all components of the preprojection real set independent of labels.
* Main theorem also has an independently checked alternate proof
  allowing coarser polynomial-in-B intermediate wall/crossing budgets,
  absorbed in source's existential exponent L; both sharp auxiliary
  conclusions are now separately proved exactly as needed. The proof
  of the source main result does not assume those auxiliaries.

## Reproducibility and limitations
Dependency-closed source-only Lean4 project with Mathlib v4.20.0 pinned
at c211948581bde9846a99e32d97a03f0d5307c31e in included manifest.
The 104 project source modules import only each other and pinned Mathlib.
No generated cache, manuscript, private logs or proof-search transcript.
The captured build logs are actual incremental builds; root will run
one independent clean replay. Run `./replay.sh` (or
`lake build R163; lake env lean AuditR163V10Full.lean`).
Explicit conditional library-side receiver theorems may take input
hypotheses, but no such unproved premise appears in the source-facing
theorems. The axiom audit prints actual types and transitive axioms
for all five numbered declarations and their substantive auxiliary
results. Standard axioms only: propext, Classical.choice, Quot.sound.
No sorry, admit or added logical axiom. This is a mathematical
formalization, not novelty certification; the source explicitly credits
Wang's prior complete scope and earlier sphere/graph results.

## Independent verification
On 2026-12-26 the separate clean source-only replay using pinned Mathlib dependencies completed successfully (6889 build tasks), and the dedicated audit printed 44 declarations, all only standard Lean axioms. All numbered V10 claims and the precise degree/crossing quantifiers were reconciled with the source manuscript. This is the numbered source scope, not a formalization of the entirety of the general external Barone–Basu theorem. The original V10 introduction credits earlier relevant results and Wang’s scope; this formalization does not claim priority over them. No paper edits or external peer review claimed.
