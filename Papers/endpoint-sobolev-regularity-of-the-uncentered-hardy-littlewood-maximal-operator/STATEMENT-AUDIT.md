# Statement correspondence: Hexagon 2612.07139v2

The three numbered main theorems of the published paper were compared with the actual source declarations. The paper uses real, signed inputs, arbitrary positive radii and allowed centers, and the Euclidean Lebesgue measure. The general operator uses the actual signed averages, not an absolute-value replacement. Its density is independently specified and cleaned only on a null set.

## Source statement map
- Theorem 1.1 (BV): R17.actual_aperture_BV, all d>=2, every aperture in
  compact positive range, all actual signed integrable BV, |D M| finite
  actual distributional polar measure with uniform bound.
  R17.actual_positive_aperture_BV for nonnegative data.
- Theorem 1.1 (W11): R17.actual_ball_W11_endpoint, all n+1>=2, all
  signed integrable W11 data defined by literal smooth compact test IBP;
  local integrability of maximal output, actual integrable distributional
  gradient and the uniform L1 bound. Stronger ball singular measure
  domination constant 1: R17.actual_ball_singular_domination.
- Theorem 1.2: R17.original_theorem_1_2, signed arbitrary integrable
  representatives with actual WeakGradient, all positive convergent
  apertures (no uniform range restriction); constructs the actual
  maximal weak gradients from Theorem 1.1, proves finite q-moment of
  every difference and the limit of q-norm plus gradient L1 norm.
  R17.actualLqNorm is the exact integral moment raised to 1/q;
  finiteness avoids the ENNReal toReal top issue.
  R17.actual_joint_W11 is the any-actual-output-gradients form,
  with the output gradients independently supplied by Theorem 1.1.
  Includes actual abs value-gradient rule and strong continuity,
  a.e representative cleaning; genuine pointwise derivative of every
  positive-radius sample, optimizer attainment, zero gradient at contact,
  genuine joint a.e gradient convergence of a subsequence, Whitney
  fine concentration, compact residual budget, and actual tail control.
- Theorem 2.1: R17.actual_general_full_BV, genuine arbitrary nonempty
  indexed collection of convex bodies/rough probability densities and
  all nonempty positive intervals, signed integrable BV, total variation,
  singular measure domination, exact local 3Q cutoff, q-th moment strong
  inequality. R17.rawGeneralBand_clean proves source density specified
  a.e. is exactly the formalized operator for every x, every interval
  and signed input, not a change of quantifiers. Source normal capability,
  uniform segment threshold and density support are retained.
  Derived exact cube local ball assertion:
  R17.actual_smallBand_source_local_BV.
- Definitions: R136.PolarGradient stores actual finite Borel variation,
  measurable unit polar vector and literal integration by parts;
  R17.WeakGradient is actual integrable vector field and test IBP.
  R136.posMax ranges every real positive radius and every admissible
  center. R17.generalBand is the actual all-parameter real supremum.


The source uses the true condition sup I ≤ ℓ(Q)/4. In `actual_general_full_BV`, r denotes the half-side, so ℓ(Q)=2r; the bound is on the cube of half-side 3r. The uniform structural normal segment criterion retains the exact threshold eta_d = 1/(256 d sqrt(d)). The moment estimate is the q-th power of strong L^q control. The actual joint theorem constructs all output weak gradients rather than accepting them as hypotheses.
