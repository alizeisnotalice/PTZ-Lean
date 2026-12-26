# R256 v4 Lean-A coverage audit (2026-12-25)
Original paper: ~/Desktop/PTZ 论文/R256/Version 4/main.tex. Isolated Lean4 v4.20.0, pinned mathlib original manifest. The user-supplied R256 files are retained. **Main theorem statement coverage: unconditional proof of both original public main theorems, growth and critical endpoint, plus their sharpness statements.** The proof of the arbitrary-filtration strong L² estimate is by a new, fully discrete fair-bit interpolation and finite-alphabet approximation, rather than formalizing Brownian interpolation and stochastic integrals. The subsequent original-filtration sparse transfer and Gundy weak bound are fully proved. The literal manuscript uses a continuous proof; its auxiliary continuous stochastic calculus statements are not claimed independently formalized. The public main statements have unchanged mathematical content from Version 4 to Version 7. The newly verified statements below are mathematical theorems over actual objects, not models with the conclusion as a premise.

## Current coverage and historical development

The chronological descriptions below were written at successive checkpoints; references to a missing bridge are historical, superseded by the final sections.

## Completed without mathematical side premises
- ActualVariation: real r-variation on arbitrary sequences via sup over every strictly increasing finite partition, measurability, monotone finite horizons and AE invariance.
- ActualLuxemburg: actual finite-list modular, Luxemburg infimum over all real positive b, equality with rational infimum for monotone gauge, and measurable full variation with original critical/alpha gauge (actual interval integral).
- ActualGaussian ... ActualLowerMain: actual Gaussian product probability on Fin N → ℝ, coordinate independence and Gaussian block laws, actual coordinate filtration and conditional expectation of terminal sum equals partial sums AE. Dyadic mesh blocks use exact finite integer interval laws. Disjoint sibling blocks yield independent standard Gaussian events; exact true interval packing into one strictly increasing mesh partition. Finite measure Fubini/counting, Gaussian PDF tail on actual interval, and Markov give actual event probability lower. For r>2 and 1/(r−2)≥exp(16)+201, J=floor(1/(r−2)), N=2^J, terminal N(0,N), probability ≥1/2 of V^r≥sqrt(N) A_r/16. Actual terminal eLpNorm equals sqrt(N) times the standard Gaussian moment norm for every exponent. This proves the stated r→2 sharp order via actual Gaussian martingale (not an asserted family/finite numerical tests).
- ActualOrliczLower/ActualOrliczMain/ActualNorms: all 0≤α<1, arbitrary b>0, actual finite Gaussian conditional martingale has probability≥1/2 of V^{Ψα}≥b sqrt(N). For each real p≥1 and every finite ENNReal K, the very same actual finite path violates both supposed strong and weak uniform norm inequalities with K. Exact statement actual_gaussian_orlicz_norm_failure. This covers the negative half of original Endpoint Theorem.
- ActualEndpointGrowth: true pointwise comparison V^r≤C A_r V^Ψ for every r>2 and every actual normed-group sequence, including r≥3 by proof of ℓ^r monotonicity.
- ActualWeights: actual extended nonnegative conditional expectation is supremum of real bounded truncation conditional expectations; measurable and authentic set-lintegral characterization on every sub-σ measurable set; actual A_p characteristic using dual weight, essSup and actual withDensity measure; Q_p(1)=1. This avoids imposing extra global weight integrability.
- ActualGaugeGeometry: true Ψ continuity on nonnegative ray, derivative on positive ray, convexity and exact modular Minkowski step for actual finite lists.

## Actual conditional upper analytical chain (not full martingale theorem)
- ActualAllocation: all real increasing partitions in [0,1], actual squared/r-powered dyadic window envelopes, genuine length allocation integrated over Lebesgue measure, no boundedness or continuity of m needed; open windows permit endpoints measure zero exactly.
- ActualModularAllocation: same deterministic result for all nonnegative gauge values, including actual Ψ.
- ActualOrliczEnvelope: true pointwise small-window double-log estimate and full low/high envelope comparison (O3 mechanism).
- ActualContinuousLux: actual real-time Luxemburg sup and deterministic full unit-window bound by max(1,sqrt(2∫Ψ-envelope)).
- ActualWindowMeasurable: proved rational points dense on [0,1]; actual uncountable window squared oscillator equals countable rational pair supremum for continuous paths; actual joint measurability in sample×time.
- ActualTailMoments: actual integer-level layer estimate, convergent square and geometric exponential series, finite uniform explicit expectation bound for low/high envelopes from local exponential-tail input.
- ActualWindowBound: real probability space, actual jointly measurable windows, true Tonelli on sample×unit-time, explicit finite constant E(V^Ψ)^2≤C(C_tail,c_tail) under *only* local sub-Gaussian window-tail input. This is the true fixed-clock-window O4(q=2) analytic inequality, not an assumed variation bound. It is not an unconditional Hilbert martingale theorem; stochastic H1/H2 not yet available in Lean.

## Newly closed actual deterministic and stopped-clock receivers
- ActualIntervalLux: exact arbitrary real interval Luxemburg definition;
  actual modular test above an infimum; nonstrict clamped partitions via
  continuous strict perturbation, exact clamped increment splitting and
  genuine Luxemburg time-split subadditivity.
- ActualShortLux: true all-u enlargement Psi(u/t)<=K_t Psi(u), using proved
  doubling and dyadic iteration; actual scaled allocation domination;
  genuine finite-density uniform small-set integral by dominated
  convergence (no boundedness assumption). Localizing the actual modular
  allocation to subintervals yields uniform short-window variation
  vanishing, and actual uniform continuity of accumulated V^Psi on [0,1].
  This is the necessary first-crossing continuity step of the paper, not
  merely finiteness of a critical variation gauge.
- ActualRationalLux: rational partitions equal the true all-real
  partition supremum on a continuous path; actual finite-sample modular
  equality, countable inf/sup and measurability at deterministic endpoints.
- ActualLuxCrossing: minimum first threshold crossing (sentinel 2 for no
  crossing on [0,1]), exact level equality by intermediate value,
  actual stopping-time property in the given real-index filtration;
  exact pathwise implication U(tau)>2 lambda gives U(sigma)=lambda and
  true variation on [sigma,tau]>lambda. No crossing or adaptedness premise
  substituted for these arguments.
- ActualGoodLambdaMoment: genuine layer-cake integration of the mixed
  strict and non-strict distributional tails, for every p>0; exact finite
  moment absorption for any A<2^{-p}, numerator delta^{-p}, no atomless law
  assumed. Infinite V-moment handled.
- ActualRandomLuxWindow: true measurable variation with random endpoints
  by countable rational partitions (with random feasibility conditions);
  actual stopped accumulated variation and real post-crossing clock
  window; {sigma<=tau} is measurable in the actual stopped sigma-algebra.
  From the conditional bound on the genuine random window intersection
  with every stopped-sigma measurable set, derive the actual stopped
  distributional inequality, then moment bound in terms of sqrt(tau).
  The theorem actual_stoppedLux_moment_from_conditional_windows assumes
  the conditional local probability input and finite truncated U-moment,
  and proves the actual result on [0,1]. No H1/H2 probability bound is
  assumed as an already-established conclusion. General horizons and
  continuous interpolation remain separate.

## Newly closed genuine original-filtration sparse mechanics W2–W5 (critical gauge)
- ActualDiscreteLuxSplit: removes repetitions from arbitrary monotone finite
  partition at exact unchanged modular cost; actual discrete interval
  Luxemburg monotonicity and modular criterion, and exact time-split
  subadditivity, with no continuous-path premise.
- ActualSparsePath: adjacent single-jump gauge bound and finite path
  splitting. The actual sparse domination retains all overshoot jumps
  and pays the next active conditional norm once, with pointwise constant
  2K+1.
- ActualSparseStops: actual first threshold stopping recursion by minimum
  over finite horizon, sentinel N+1; all genuine stopping-time conditions,
  advanced nodes and termination at most N+1 steps, adaptation to original
  filtration and actual pre-stop variation/norm bounds.
- ActualSparseDomination: pointwise finite-horizon bound for the generated
  recursion; actual all-time variation equals increasing supremum of finite
  interval variations.
- ActualSparseConditional: actual nested active sets and disjoint good
  sets. Local deterministic conditional crossing budget transfers to each
  random stopped-sigma measurable set by partitioning into true values of
  the stop. Exact (1−q) conditional good-set mass bound.
- ActualLocalSparseWeak: actual Doob weak L1 from mathlib's maximal
  inequality for nonnegative submartingale. For genuine conditional
  martingales, a local dyadic initial-norm bin uses the restricted terminal
  f·1_D (no variable-vector pullout assumed); exact indicator conditional
  expectation transfer and mass bound. Positive bins are disjoint, cover
  every relevant crossing, and give local budget 2(C+1)/K for the entire
  adapted test set. The whole-class actual unweighted weak variation
  inequality is the only variation premise of this receiver.
- ActualConditionalNorm: continuous linear maps commute with the actual
  Bochner conditional expectation, proved by uniqueness on genuine set
  integrals. Hilbert norm comparison uses countable dense real inner
  directions and a single exceptional null set; true zero-event
  persistence via restricted integral and later conditional expectations.
  Thus actual_sparseDomination_condExp is unconditional for integrable
  separable real Hilbert-valued inputs; actual_sparseGood_condExp uses
  only the actual unweighted weak variation inequality plus K≥4(C+1),
  yielding 1/2 conditional sparse good-set mass on every stopped-sigma
  test set. Neither theorem presupposes a model's sparse family, norm
  comparison, zero-persistence or local crossing conclusion.
These W2–W5 proofs cover the critical Orlicz gauge; a separate parameterized
r-variation receiver and weighted W6 remain. No claim the missing
stochastic unweighted upper estimate has been proved.

## Newly checked W6 finite-density genuine weighted receiver (both exponent ranges)
- ActualWeightedBayes: actual weighted conditional-expectation identity
  E_mu(w F)=(E_mu w)(E_{w dmu}F), for nonnegative measurable finite
  densities and integrable pairing inputs. Proof through actual weighted
  set integrals, uniqueness and scalar pullout; no unproved quotient or
  nonzero-denominator convention.
- ActualMaskedJensen: actual real negative-power convexity and tangent;
  simultaneous dense positive tangent parameters prove
  E(1_E sigma^q) >= b*(E(1_E sigma)/b)^q, q<=0, b>0. Positivity of
  masked first moment follows from the actual zero event. When b>=1/2
  the exact lower factor 2^{q-1}(E sigma)^q holds. Moreover the hypothesis
  b>=1/2 follows a.e. on A from the genuine adapted mass test
  (1/2)mu(D∩A)<=mu(D∩E) for every adapted measurable D.
- ActualSparseBilinear: actual p>=2 single adapted node coupling the above
  Bayes and Jensen, exact integrability and real bound
  integral_A E(sigma F) E(w G) <= 2^{p-1} Q integral_E
  E_{sigma dmu} F E_{w dmu} G sigma^{2-p}, for bounded nonnegative
  pairing inputs and finite densities, actual conditional Ap bound.
- ActualDoobStrong: actual finite-level nonnegative CE maximal strong p
  for every real p>1, with explicit moment factor 2^p p/(p-1). Derive
  truncated weak inequality from genuine Doob, then exact power layer
  cake under the actual density f dmu and original measure. No assumed
  strong Doob theorem or arbitrary distribution model.
- ActualWeightedDoobHolder: genuine mixed Doob integral with dual weight
  w=sigma^{1-p}, exact real-power splitting, actual Hölder and two actual
  weighted measures. Explicit constants and no dependence on horizon.
- ActualPositivePullout: actual nonnegative possibly unbounded adapted
  tests against true conditional expectation. Truncation and monotone
  convergence justify the identity of nonnegative integrals, no prior
  product integrability/overshoot assumptions.
- ActualSparseWeightedFamily: actual finite sparse averaging operator
  summation, nonnegative conditional pairing, disjoint good masks and
  weighted Doob-Hölder bound; p>=2 bilinear bound with no cardinality or
  horizon dependence.
- ActualPositiveDuality: obtain the true Lp moment from all bounded
  nonnegative measurable test pairings without assuming output Lp;
  truncated output tests and monotone convergence.
- ActualSparseWeightedNorm: actual p>=2 norm bound for bounded relative
  input F (actual input sigma*F), finite positive weights and genuine
  conditional Ap bound. Negative-power integrability derived from dual
  weights; no output boundedness. 
- ActualSparseDualExponent: actual sparse operator self-adjoint positive
  pairing, exact dual-weight power identity and Q^{1/(p-1)} characteristic
  transfer; true 1<p<2 bounded relative-input norm via p'>2 swap and
  bounded tests. Thus both exact Ap exponent branches of W6 are checked
  for finite positive densities and finite sparse families with actual
  adapted masks and disjoint good subsets. General relative inputs,
  exhaustion of non-integrable weights, and generated-random-stop-to-
  deterministic-label decomposition are next; this is not yet the full
  weighted stochastic theorem.

## W6 finite positive weights: arbitrary integrable relative input
- ActualCondExpMonotone: genuine conditional-expectation nonnegative
  monotone convergence on a true finite measure space, with integrable
  terminal limit, from exact set integral means and monotone convergence
  followed by a.e. uniqueness.
- ActualSparseMonotone: simultaneous actual CE monotonicity at each
  finite family node, exact finite sum / directed supremum identity,
  positive-power supremum identity and genuine weighted output moment
  limit under every absolutely continuous target measure.
- ActualSparseFiniteWeight: remove bounded relative-input restriction
  through min(F,k) and actual original-filtration sparse moment limit.
  actual_sparse_weighted_norm_finite for every real 1<p<infinity gives
  the finite-positive-density W6 uniform norm estimate with exact two
  Ap exponent branches. Actual physical input is sigma*F and F may be
  any nonnegative measurable integrable function under sigma dmu;
  output moment and all norm powers are genuine ENNReal integrals.
  The factor is 2^{p-1}Q (p>=2) or 2^{p'-1}Q^{1/(p-1)}
  (1<p<2), times explicit Doob factors depending only on p.
Remaining: convert global extended Ap and physical weighted input to
this finite-density receiver, active random-stop decomposition, and
weight exhaustion. Unweighted stochastic H1/H2 still not claimed.

## Entire actual finite-weight critical-gauge upper transfer from unweighted weak
- ActualApFiniteBridge: positiveCondExp on ordinary integrable weights
  agrees a.e. with the genuine Bochner conditional mean through actual
  monotone CE convergence. True extended actualAp essential supremum
  gives the real conditional product bound at every level, with exact
  dual weight conversion.
- ActualSparsePhysicalInput: actual physical nonnegative Lp(w) input
  (not an assumed integrable relative input): division by positive
  sigma, exact genuine weighted norm identity, integrability of relative
  f/sigma under sigma dmu from its finite p-moment and finite density,
  and exact original sparse operator upper bound.
- ActualSparseLabels: actual generated random first-crossing stops
  partitioned into finite (node,time) deterministic labels. Exact
  adaptation at label time, pairwise disjoint genuine good subsets,
  half-mass budget via true local weak bound on each adapted test, and
  exact equality of the labeled averaging operator with the original
  recursive sparse node mass.
- ActualWeightedCritical: true finite-horizon and all-discrete-horizon
  original conditional-expectation weighted critical Orlicz upper
  inequality, with actual separable real Hilbert input, finite positive
  dual weights and actualAp bound. Exact pointwise sparse domination,
  label family, W6 and nonnegative moment powers combine, followed by
  genuine increasing horizon supremum. The ONLY remaining variation
  premise is the whole-class actual unweighted weak critical estimate;
  ordinary input integrability and finite positive density assumptions
  are still displayed. Neither continuous stochastic calculus, the
  weak critical theorem, nor non-integrable weight exhaustion is
  asserted to have been formalized. The r-power gauge upper version
  also remains separate.

## General positive finite-valued weights: full F0 exhaustion and r-growth transfer
- ActualWeightExhaustion: strictly positive actual extended conditional
  means, finite Ap forces both initial means finite a.e., actual F0
  gates (both extended means <=N) measurable, increasing and cover a.e.
  True weighted integrability on each gate from positiveCondExp's exact
  set-integral identity, extended conditional expectation agrees on
  every adapted restriction, and the actualAp characteristic does not
  increase under F0 restriction.
- ActualLocalConditional: measurable first-gate index, selected exclusively
  from the F0 weight gate; genuine localized conditional expectation,
  defined via the first gate's restricted measure. It is adapted at every
  original filtration time and equals each larger gate's true conditional
  expectation a.e. on that gate whenever the input is integrable there.
- ActualWeightedExhausted: original physical Lp(w) input implies ordinary
  integrability on every finite-weight gate (actual Hilbert norm and
  genuine relative-weight identity). actual_weightedCritical_generalWeights
  proves the exact W6-weighted critical Orlicz all-discrete-horizon upper
  bound through the actual F0 exhaustion, for every p>1, without global
  ordinary input or weight integrability assumptions. Weights are strictly
  positive finite-valued NNReal and dual; finite extended actualAp.
  The localized conditional path is genuinely adapted. The ONLY remaining
  variation premise is the real unweighted weak inequality on every finite
  measure for this filtration. Also actual_weightedR_generalWeights
  integrates the already-verified exact gauge domination for all r>2,
  with the true allGrowthC*growthA(r) factor. Thus the whole weighted/strong
  r-growth upper transfer and original weight exhaustion have been
  mechanized; the underlying unweighted critical weak bound and
  continuous stochastic H1/H2 remain NOT formalized. Ordinary a.e.
  version replacement for extended-valued weights, and complex
  realification if required, are distinct remaining scope checks.

## Genuine Gundy weak-(1,1) transfer; all weighted consequences from strong L² alone
- ActualLuxPathTriangle: actual discrete interval Luxemburg translation
  invariance, path triangle inequality and upper bound by total adjacent
  variation, with original critical gauge.
- ActualGundyGoodSets: nested adapted no-crossing sets for actual Hilbert
  conditional means; disjoint first-crossing layers; weak Doob budget
  mu(A_N^c)<=I/a, I=integral norm(f); actual summed crossing-jump norm
  cost <=2I.
- ActualConditionalInner: genuine Hilbert Bochner conditional-expectation
  pullout against bounded adapted vector tests, proved via measurable
  bounded simple approximation and dominated convergence.
- ActualGundyIncrements: true clipped good increments u_k and actual
  predictable compensator v_k=E_k u_k, with conditional cancellation
  v_k=-E_k(1_{D_k} d_k), summed integral norm budget <=2I and good
  martingale increments with conditional mean zero and bounded norm.
- ActualGundyEnergy: exact clipped one-step energy ledger, actual Hilbert
  conditional orthogonality with predictable vector test, telescope;
  sum of integrals ||u_k-v_k||² <= 6aI.
- ActualGundyPaths: corrected good process is the actual conditional
  expectation martingale of its terminal Hilbert sum, exact orthogonal
  terminal L² identity, and on the genuine good event its variation plus
  the compensator's adjacent path variation controls the original path.
- ActualGundyWeak: if the whole-class, true unweighted critical strong L²
  estimate is D in squared-norm normalization, derive exact weak L1
  probability upper (5+24D)I/a for every integrable Hilbert terminal input.
  The proof uses genuine Markov/Doob, good energy and compensation, then
  increasing union across horizons. This no longer assumes weak1.
- ActualStrong2Weighted: combining actual unweighted strong L² => weak1
  with W2–W6 and F0 weight exhaustion yields the genuine critical and
  all-r weighted bounds under ONLY the true strong unweighted L² estimate
  on finite measures for that filtration, with explicit multiplier
  2*(4*(6+24D))+1 and the actualSparseFactor(p,Q).
- ActualLocalConditional agrees with the original global conditional
  expectation a.e. whenever the latter has ordinary integrable terminal
  input. Thus general weight localization is not merely an abstract model.
The actual unweighted critical strong L² itself is NOT claimed. A direct
discrete alternative to stochastic calculus, using symmetric finite
binary martingale refinement and linear predictable-energy interpolation,
is being investigated, not counted as proved yet.

## Unconditional real finite fair-bit Hilbert critical strong L² (discrete predictable clock)
An independent finite-tree route avoids the absent stochastic-calculus
library. Related prior equiprobable binary/Brownian embedding and sharp
sqrt-log L² proof is Ziming Wang, Hexagon 2612.06047v1 (Dec 22), §4.2
pp.13–16 Eqs.(4.3)–(4.4); no Zenodo/Lean priority claim is made. This
implementation uses the actual predictable energy clock of arbitrary
symmetric two-point Hilbert increments, not an assumed Brownian law.
- ActualBinaryCosh: true convexity of cosh(sqrt t) on [0,infinity) by the
  actual positive-term power series and pow convexity; exact Hilbert
  symmetric two-point potential inequality
  (cosh(l||x+v||)+cosh(l||x-v||))/2 <=
  cosh(l||x||) exp(l² ||v||²/2).
- ActualBinaryHitting: recursive finite fair-bit average, actual node
  history, signed Hilbert path and predictable energy. True event
  equivalence to the existence of a reached prefix with energy<=B and
  norm>=r; backward potential bound 2 exp(-r²/(2B)) from zero.
- ActualBinaryInterpolation: true continuous piecewise-linear path
  on the squared-increment clock, actual prefix endpoint identities,
  zero-energy intervals exactly constant, one fractional jump displacement
  <=sqrt of its occupied clock length.
- ActualBinaryWindowTail: arbitrary real deterministic [a,a+B] on the
  actual interpolated path; initial partial jump, interior complete
  prefix and final partial jump carefully handled. Backward tree proof
  yields P(oscillation>R)<=2e exp(-R²/(32B)).
- ActualBinaryMeasure: recursive finite average equals actual normalized
  Fintype sum on length-N Boolean vectors. Event probabilities agree with
  genuine PMF.uniformOfFintype.toMeasure, not a model premise.
- ActualBinaryWindowMoment: arbitrary actual unit-clock windows satisfy
  the analytic local exponential tail; actual_binary_unit_window_L2
  invokes the genuine continuous critical variation moment receiver.
- ActualBinaryPathLux: exact binary path concatenation, prefix
  monotonicity, interval reindexing, all finite partitions, actual
  repeated-clock-point transfer via genuine nonstrict continuous
  modular result. Actual full finite variation <= continuous unit-clock
  variation when total energy<=1.
- ActualBinaryScale: genuine scaling of Hilbert vectors, clock and
  discrete Luxemburg norm. exact actual_binary_energy_variation_tail:
  P(Energy<=B, critical variation>r)<=binaryWindowD*B/r².
- ActualBinaryGoodLambda: genuine first-prefix-crossing probability
  composition, first discrete overshoot charged by the actual small
  energy budget, post-crossing variation and true subtree Markov bound;
  actual unweighted distributional good lambda with coefficient
  4*binaryWindowD*delta² on finite fair-bit probability space.
- ActualBinaryStrong2: exact conditional symmetric square-energy
  identity by actual Hilbert parallelogram, actual uniform expectation
  up to the same numerical normalizations. Unconditional
  actual_binary_critical_strong2 for ALL finite fair-bit trees with
  arbitrary predictable vectors v:List Bool->H:
  integral V_Psi^2 <= binaryCriticalD * integral ||terminal walk||².
  Absolute binaryCriticalD is a genuine real finite constant, obtained
  by good-lambda absorption with delta=1/(8*(binaryWindowD+1)).
The binary result is unconditional and not a bounded-step restriction:
every vector may be arbitrarily large or small and depend on the
entire earlier history. It is NOT yet the full arbitrary martingale
theorem. The remaining real probability bridge is finite multi-branch
laws via dyadic transition approximation, and arbitrary filtration L²
approximation by actual finite nested measurable partitions. The
existing Gundy and all weighted transfers then apply.

## Historical open bridges (superseded for the main theorem statements)
1. Actual continuous probability/filtration and continuous martingale interpolation from arbitrary finite discrete Hilbert conditional martingale; Brownian/quantile construction + continuous version.
2. Actual matrix/trace quadratic variation, Itô/cosh-supermartingale, time change (including flat bracket and stopping measurability), BDG/Doob as needed. The pinned mathlib does not expose Brownian construction or stochastic integral/Itô/DDS/BDG at these scopes. Present actual window and stopped-clock theorems do not claim H1/H2. Public RemyDegenne/brownian-motion README describes stochastic integration as still in development toward Ito's lemma; no compatible proof imported.
3. Extension from the verified unit stopped-window moment receiver to all horizons/time-change; conditional local-window probability from H1/H2, a.e. modification and truncation; weak1 is now proved from the true critical strong L² via actual discrete Gundy. Actual Luxemburg continuity, adaptation, first crossing, and distributional good-lambda integration are now proved.
4. W2–W5 critical-gauge actual sparse mechanics are proved above, conditional only on the genuine whole-class unweighted weak estimate for W3/W4. True general-positive-finite-valued-weight critical and all-r upper transfer is now proved above from the actual unweighted weak estimate; actual finite-density W6 both exponents for arbitrary integrable relative inputs, conditional Bayes/Jensen, and strong Doob are proved above; original scalar structure proofs not accepted as the actual object proof.
5. Complex realification / a.e. version scope, and unconditional unweighted critical strong L² theorem; actual weighted all-horizon receiver and all-r quantitative implication are now proved.
This records the former checkpoint, before the fully discrete arbitrary-filtration theorem was completed. No new mathematical sorries, axioms, opaque fake implementations, or logical assumptions inserted as target fields.

## Final closure of the unweighted strong L² bridge (new independent discrete proof)
- ActualBinaryTerminal/ActualBinaryBlock/ActualKernelDyadic: actual arbitrary terminal fair-bit conditional means, arbitrary predictable Hilbert increments, actual energy identity and decoder-prefix restriction. The real block-boundary discrete martingale is a subsequence of the fair-bit refined filtration; neither its variation nor energy is assumed bounded.
- ActualFiniteLuxContinuity/ActualDyadicKernelApprox/ActualKernelStrong2: finite endpoint continuity, explicit dyadic floor-rounded probabilities and decoder construction, convergence of the finite-alphabet terminal conditional law, and true all finite stochastic kernels (arbitrary finite alphabets, transition weights, horizon, terminal Hilbert values).
- ActualAtomKernel/ActualAtomAverage/ActualAtomStrong2: induction from real, nested, measurable prefix atoms; probabilities and weighted path means are actual normalized atom masses and integrals; zero-mass atoms are handled. The strong L² result on the law coincides with the original atom filtration, with actual input Jensen.
- ActualSimpleLabels/ActualCondExpSimple/ActualAtomProjectionError/ActualFiniteLuxL2: same-level simple approximations to real Hilbert conditional expectations, actual nested measurable prefix partitions, true atom-average projection in the underlying measure. Explicit finite variation perturbation bound by the sum of pointwise path norm errors; L² convergence with epsilon absorption. 
- ActualCriticalStrong2: actual_critical_strong2_finite_real, for any finite measure space, any filtration on natural-number time, any finite horizon and any square-integrable function into a complete separable real Hilbert space. No restrictions on atoms, filtration cardinality, bounded increments, or event probabilities.
- ActualCriticalMain: actual_critical_strong2_all takes the monotone supremum over all finite horizons. The existing actual Gundy decomposition gives actual_critical_weak and actual_r_weak; the original-filtration sparse weak-to-strong transfer gives actual_weighted_critical_integrable and actual_weighted_r_integrable. Thus all main unweighted and weighted estimates are unconditional.
- ActualWeightRepresentative: a.e. measurable positive finite weights have actual positive finite measurable representatives under the original measure; actual conditional extended nonnegative expectation, A_p and withDensity are invariant under this modification; the exact gamma_p exponent is extracted from the explicit sparse constant. Actual Q_p is the supremum of essential suprema of the product in the paper, with extended nonnegative conditional expectations to accommodate nonintegrable global weights.
- ActualR256NormStatements: actual weak-L1 norm is the supremum of t times the strict tail for t>0; actual Gaussian product realizes both matching lower bounds with an explicit p-dependent positive constant. Together with the earlier actual_gaussian_orlicz_norm_failure this is the full sharpness part, for all p and alpha in the paper.
- ActualR256Final: final theorem statements actual_R256_endpoint_weighted, actual_R256_growth_weighted, actual_R256_endpoint_weak, actual_R256_growth_weak, and their four actual_R256_complex_* counterparts. H is arbitrary complete separable real or complex Hilbert space with its Borel sigma-algebra. Realification preserves the norm and Bochner conditional expectation. The weight is any a.e.-measurable w:Ω→ENNReal with 0<w<∞ a.e. and finite actualAp. f is integrable; its weighted Lp integral is finite when that estimate is nontrivial. This is exactly the main-paper norm inequality on the stated probability spaces, and works on all finite measure spaces. The actual weighted input expression equals mathlib eLpNorm by actual_R256_input_LpNorm_eq (p>0), and the weak input equals eLpNorm f 1. 
- Original references and novelty note: Zorin-Kranich's variation endpoint question and Gaussian lower mechanism credited; prior Ziming Wang Hexagon 2612.06047v1 explicitly uses length-window allocation and scalar equiprobable binary embedding for the sharp L² growth, and is acknowledged as relevant prior for the proof architecture. No external Lean theorem, assertion of Brownian existence, or user-supplied model field is imported as an unproved receiver. The paper's continuous H1/H2/DD-S path is not itself separately certified; the new direct discrete route proves the very same public growth/endpoint theorems without it. This is standalone theorem formalization, not a human referee report or a novelty assessment.

## Reproduction
From isolated lane-A directory: ~/.elan/bin/lake build R256 && ~/.elan/bin/lake env lean audits/R256ActualCheck.lean. Independent expanded literal lower and Orlicz statements are checked alongside explicit theorem-body axiom audit. All printed axiom sets exclusively propext, Classical.choice, Quot.sound. SHA manifest below.

## Final verified artifact
Actual source modules: 94; actual source lines: 12353. The whole R256 library build completed successfully, and all 391 explicit axiom audit entries use only the three ordinary Lean mathematical axioms.
