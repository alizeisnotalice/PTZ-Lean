# PTZ reusable Lean method: genuine occupation identities for monotone AC paths

Verified in R363 using the pinned Lean/Mathlib dependency lock.

## Stable generic tools
- ActualPrimitive: construct the nonnegative Borel RN density of a genuine
  continuous monotone Lebesgue–Stieltjes measure and prove the interval
  primitive. No derivative premise is assumed.
- ActualPrimitiveCalc: map each restricted Stieltjes measure under the
  monotone path to volume on its image interval; genuine measurable
  substitution, including flats. Monotone chain rule via interval
  primitives instead of silently invoking an unavailable a.e. FTC.
- ActualPrimitiveProduct: signed primitives split into increasing
  positive/negative accumulation paths; polarization proves squares and
  products, followed by finite product rules.
- ActualAERate: ordinary a.e. differentiability of the interval primitive
  with its actual rate from Lebesgue differentiation on the sliding
  midpoint interval. The midpoint balls supply two-sided derivative slopes.
- ActualMeasureDomination.measure_le_of_positive_compact_tests: transfer
  nonnegative continuous compact test inequalities to true Borel measure
  domination, deriving local finiteness of the left-hand measure.
- ActualPathBand.exists_strict_crossing: extract last-low before first-high
  crossing of a genuine continuous trajectory via compactness and IVT.

## Validating template
Separate actual geometry, actual measure/probability law, interval primitive,
ordinary derivative fidelity, and global measure receiver. Keep actual
closed/open boundaries: one-sided derivative can differ at a kink. Change
the majorant only at the raw null threshold and prove Stieltjes substitution,
rather than assume the time preimage of the threshold is null. This is
essential when the path has flats.

## Reuse limits
No general multidimensional AC change of variables is claimed. The monotone
substitution is one-dimensional with locally integrable nonnegative rate.
The measure domination lemma here uses real-line Urysohn and regularity.
The independent Exp mixture tools are specific to the exact product loss
law, not to arbitrary dependent inputs or all centered maximal operators.
