# R248 source-facing formalization audit

## Source and statement lock

Published source: *Riesz Transforms in Ball and Cube BMO*, Hexagon 2612.07294v2 (https://hexagonmath.org/2612.07294v2), source main.tex SHA256 90fa9ae436c84cbbc0ca2d14f6b9b26a59a2095453ba73752979b8d2e4cf0eef; source ZIP SHA256 b8f674b26e57b865158b781b5828a9aefc14631abfb36f6864dc0bad58855a07. The sole numbered theorem in the source is Theorem 1.1: with universal c,C>0, for d>=1, either Euclidean-ball or axis-parallel cube basis and p=1,2, the first coordinate Riesz transform's L-infinity to geometric BMO_p norm is bounded below by c sqrt(log(d+2)), below the vector norm, which is bounded above by C sqrt(log(d+2)).

No source or manuscript change was necessary. The final declarations are `R248.Actual.paper_R248_main_unconditional` (all pointwise bounded measurable unit-ball reps) and `R248.Actual.paper_R248_actual_Linfty` (literal Mathlib Lp with p=infinity for complex-valued Lebesgue functions). They are both unconditional existential-universal theorems; the latter is the preferred paper headline.

| Manuscript quantifier or mathematical object | Actual Lean form |
|---|---|
| c,C universal strictly positive, before dimension/basis/exponent | Exists c C : Real, 0<c and 0<C and forall d:Nat, (hd:0<d) -> forall b p |
| All integer dimensions d>=1 | all Nat d with 0<d; finite initial segment proved by actual finite-dimensional bound and positive scalar norm, not an extra assumption |
| Both geometric bases | GeometricBasis.ball and .cube; geometricRegion actual Euclidean closed balls and coordinate cubes (boundaries null in positive dimension) |
| p=1,2 | OscExponent.one and .two with normalized centered real oscillation or square-root mean square; both quantified |
| Complex L-infinity unit ball | ActualLinfty = Mathlib Lp Complex infinity volume, ActualLinftyUnit = subtype norm <=1; exact AE representative and norm equivalence both directions |
| Riesz transform | Actual Euclidean Fourier L² multiplier -i ξ_j/‖ξ‖ with true strong L² heat clock, exact classical kernel away from support, actual local extension via bounded truncated input plus absolutely integrable kernel difference |
| First scalar coordinate | Fin d index 0 corresponds to paper coordinate 1 |
| Vector operator | Actual finite sum of squared coordinate differences, Euclidean length |
| All geometric test regions | Full supremum over every center c, radius r>0, all admissible cutoffs; cutoff independence and AE-input independence verified |
| Operator norm scalar <= vector | exact full_scalar_le_vector, transferred to actual quotient L∞ norm |
| Lower and upper logarithmic dimension order | Both inequalities with identical sqrt(log(d+2)); universal constants (sharp order, not claiming optimal numerical multiplicative constants) |

The proof treats the standard Fourier Riesz operator by true L² extension and the classical kernel off support. The bounded-data local definition is the standard subtractive tail extension modulo constants. No fictitious scalar transform, finite-dimensional matrix surrogate, preassumed bound, or probability model replaces the actual operator. The formalized theorem is an operator norm statement, not an additional pointwise principal-value convergence theorem for every bounded representative.

## Proof map

- Actual operator, cancellation and extension: ActualRieszCore, ActualRieszDivergence, ActualFourierCompat, ActualConvolution, ActualHeatClock, ActualTruncatedKernel, ActualClassicalKernel, ActualExteriorKernel, ActualKernelDecay, ActualBoundedExtension, ActualLocalExtensionLimit, ActualExtendedOscillation, ActualFullNorm, ActualLinftyRepresentatives, ActualLinftyNorm.
- Actual BMO atom test, near-region L² and affine normalization: ActualBMO, ActualBMOAtoms, ActualBMOReceiver, ActualCubeAffine, ActualBallAtomNormalize, ActualBallAffineExterior. The geometric region and normalization are actual Lebesgue measures.
- Ball upper: true normalized actual Haar surface measure and polar transport, actual Poisson reproducing for true harmonic functions (Kelvin/Green and divergence proof), beta mixture and actual harmonic spectrum; true orthogonal radial and tangential gradient projections, scalar derivative and integrated spectral estimates. ActualSphereSpectralIntegral proves the genuine integral with C=100 for all true L² spherical vector fields d>=3. ActualBallUpperPolar/ActualBallUpperSlice/ActualBallUpperPointwise/ActualBallUpperEnergy/ActualBallUpperSpectralReceiver/ActualBallUpperTransportTools/ActualBallUpperTransport/ActualBallUpperTonelli prove the full physical real cancellation and Tonelli receiver. The exact BallSpectralBound argument is instantiated by the independently kernel-proved sphereD_integral_bound in ActualBallAtomEndpoint. ActualBallAtomEndpoint proves real/complex atom upper C=602 in d>=3 for both oscillations.
- Cube upper: true interval boundary and Hardy/curvature estimates, actual heat density/posterior product, weighted divergence/dissipation, real bounded-to-unbounded approximation, small/middle/large heat time estimates; physical Fourier heat clock and affine geometric atom endpoint. ActualCubeFull proves uniform actual vector/scalar upper for all d>=1, both p.
- Both lower: true compact bounded input given by disjoint shells with true frequencies, support/separation and AE classical kernel output. ActualShellDerivativeBridge, ActualShellCoefficient, ActualShellResponse prove actual normalized response, coefficient positivity, genuine Lipschitz and absolute remainder. ActualCubeTransverse, ActualCubeLowerLaw, ActualCubeFreeze, ActualLacunaryReceiver, ActualCubeLowerReceiver, ActualCubeShellAverage, ActualCubeSharpLower give actual cube per-fiber phase freeze and conditional averaging with nonzero lower. ActualSphereCoordinateDensity, ActualSphereWindow, ActualBallLowerFinal give genuine ball angular density and radial shell averaging. The lower window density is established through actual normalized Gaussian direction law (rigorous alternative to the source's brief beta-density route).
- All dimensions: ActualLowerFallback proves strict actual scalar norm positivity using actual Fourier injectivity; ActualUniformFinish proves finite initial segment absorption together with actual finite-d upper. ActualPaperAssembly and ActualPaperMain complete both headline variants.
- All four values of (basis,p) are covered, with arbitrary a.e. bounded complex data; no restriction to smooth, discrete, radial or polynomial input.

## Validation

Every local dependency of ActualPaperMain is included as Lean source, plus umbrella R248.lean, complete pinned manifest and toolchain. Each local module had a successful kernel compilation in the working branch, and the final named paper theorems were compiled with their exact dependency closure. The accompanying AuditR248Full.lean runs #check and #print axioms on both headlines and the core true proof modules. Source-only archive contains no prebuilt olean, compiler caches, native inference artifacts, private experimental data, or private iterative files. An additional fresh clean replay is to be done by the integrating reviewer; do not conflate the primary kernel check with that independent replay.
