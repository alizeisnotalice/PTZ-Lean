# R144 Version 5 full actual-object formalization

Paper: /Users/zzh/Desktop/PTZ 论文/R144/Version 5/main.tex, Theorem 1.1.

The main inequality is now unconditionally kernel-checked on actual
mathematical objects (the mathematical assumptions are exactly separable
complete complex Hilbert space, finite positive Borel measure on its unit
ball). No RKHS, minimum, energy, measure approximability, operator norm
identity, dyadic comparison, or weak maximum principle is a free model
field. No new logical axioms, sorry/admit, external mathematical premises,
or finite-only substitute remain.

## Semantic correspondence

- Unit ball: Ball H = actual subtype {x : H | ‖x‖<1}; Hilbert H is
  NormedAddCommGroup + InnerProductSpace ℂ + CompleteSpace +
  TopologicalSpace.SeparableSpace. Borel structure explicit.
- ActualPositiveKernel proves positivity of true K: finite Gram matrix
  square-root factorization, all entrywise powers, convergent geometric sum.
- ActualRKHS constructs DruryHilbert as Hausdorff completion of actual
  finite-support coefficient Gram seminorm using this proved PSD; kernel
  vectors reproduce exactly, evaluation is continuous in ball variable and
  injective as a function realization (true RKHS). Lean uses conjugate-linear
  first inner product; paper uses linear first. paper_orientation_kernel
  gives the conjugate kernel in the other convention, paper_orientation_norm
  proves identical squared embedding norm, and R is real symmetric.
- ActualAtomic proves actual atomic norm=energy and box mass <=81s,
  genuine support-selected near/far dyadic shell sum yields U<=1440.
- ActualEquilibrium proves existence of actual finite equilibrium weights by
  Hilbert projection onto the finite kernel hull; normalizing gives mass =
  Hilbert norm² = c; potential >=1 on finite original set, equals 1 on
  support, <=1440 everywhere.
- ActualCapacity proves true closed convex hull projection, finite charge
  approximation from strictly smaller capacity, and norm positivity.
- ActualProbabilityEnergy proves genuine Borel probability double-integral
  energy = constructed Hilbert barycenter norm²; actual atomic Borel
  probabilities and Bochner barycenters; true energy infimum exactly equals
  convex-hull capacity. Measures on subtype E are genuine Borel probabilities
  on E, as in the paper.
- ActualDyadic proves actual signed real-charge mixed energy and ordered
  Hilbert norm identity, strong capacitary finite-level inequality with exact
  coefficient 2881; each level approximated by true finite charges.
- ActualEmbedding proves on true finite Borel measures on separable complete
  Hilbert ball: Polish inner regularity, compact-to-measurable testing,
  weighted dyadic sums, nonnegative integrals (including unbounded case),
  re/im complex norm identity and upper coefficient 17286, true necessity
  coefficient 1 via normalized closed-hull projection. The actual extended
  suprema embed and compact capacity test compare by actual_R144_main:
      capacityConstant μ ≤ embeddingNormSq μ
      ∧ embeddingNormSq μ ≤ 17286 * capacityConstant μ.
  This is exactly the paper's comparison of squared norm and B_mu, and
  covers infinite values.
- ActualAttainment independently proves actual probability measure minimum:
  affine continuous kernel evaluation functions on compact E have a bounded
  functional from the closed hull point, Hahn-Banach extension preserves norm
  <=1 and constant 1 proves positivity. Riesz-Markov-Kakutani constructs real
  Borel probability with all kernel scalar integrals as prescribed, hence
  exact Hilbert barycenter. actual_probability_minimum gives IsLeast of all
  genuine probability double energies, and probabilityCapacity E equals
  its reciprocal. Empty set capacity 0.
- ActualOperatorNorm constructs bounded complex-linear evaluation
  map DruryHilbert →L[ℂ] Lp ℂ 2 μ whenever the embedding ratio is finite,
  proves actual a.e. evaluation and exact opNorm square equality to extended
  ratio. If ratio is infinite, no finite bound exists by the equivalence
  lemma. No claim about multipliers, as excluded by the paper.

## Verification

- lake build R144: PASS.
- lake env lean audits/R144ActualCheck.lean: PASS. Independently expands
  literal compact probability double integral, existence of minimum and
  numerical ratio inequality, not merely a theorem name.
- 16 #check/#print axioms reports: only propext, Classical.choice, Quot.sound.
- Original archive unchanged; all new material isolated. Validate pinned
  Lean 4.20 and mathlib via copied lean-toolchain/lake-manifest.json.
- No sorry/admit/custom axiom in actual modules. Exact source checksums
  recorded under audits/R144-sha256.txt.

The proof uses a different equivalent equilibrium route (finite positive
atomic charges + closed hull + Hahn–Banach/RMK attainment) rather than
repeating every measure-support step of the paper. All statements needed
for the actual theorem, including minimum attainment, are proved.
