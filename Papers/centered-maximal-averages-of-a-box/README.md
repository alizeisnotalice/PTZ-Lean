# Centered Maximal Averages of a Box (R363)

This is the Lean 4 formalization package for the accepted submission of
*Centered Maximal Averages of a Box*, Hexagon 2612.07597v1, by Yibo Peng,
Haotian Tang and Zhihao Zheng.

## Reproduction

The source-only package requires Lean **v4.20.0**, the pinned Mathlib commit
in `lake-manifest.json`, and its dependencies. Install the pinned Mathlib
cache and run (from this folder):

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build R363
lake env lean R363/ActualAudit.lean
```

The `R363.lean` umbrella imports the final actual mathematical declarations.
No custom axioms, admitted proofs, or proof placeholders occur in this
dependency closure. The unmodified legacy algebraic intermediate receivers
do have premises, but these premises are proved for the actual geometric
objects, in `ActualPathBand` and `ActualOccupationBand`; neither is a premise
of the final theorem. See the exact statement mapping below.

## Full original numbered statements

| Manuscript | Lean declaration | Actual scope |
|---|---|---|
| Theorem 1.1 | `R363.paper_main_actual` | All positive side halfwidths in every finite dimension; each width in the same prescribed real-indexed chain is positive, nondecreasing and locally absolutely continuous, at least one tending to infinity at the positive end. Actual Lebesgue volumes of Q, R_l and Q intersect (x+R_l), true supremum over all real l. For every lambda > 0, weak (1,1) constant 1. Exact supremum equals volume Q when all widths shrink at the negative end. |
| Lemma 3.1 | `R363.paper_lemma_3_1`, `R363.paper_lemma_3_1_eq` | For every nonnegative Borel extended-real test, actual weighted occupation inequality on the positive half-line, and equality for shrinking chains. T=-log A on positive averages and T=+infinity at zero; the actual physical P_l density is A_l/volume Q, and P_l(T=+infinity)=0 is proved. |

The dimension is not fixed to examples: `ActualBoxChain d` ranges over any
natural d; the unbounded-coordinate premise entails d>0. The ordinary
locally absolutely continuous condition for continuous monotone functions
is represented by absolute continuity of their actual Lebesgue--Stieltjes
measure. `monotoneLocallyAC_iff_primitive` proves equivalence in Lean to the
standard local Lebesgue integral representation with a nonnegative Borel
locally integrable density. `Primitive.ae_hasDerivAt` and
`actual_logRate_ae_deriv` identify the actual RN rates with the ordinary
derivatives almost everywhere via Lebesgue differentiation on sliding
midpoint intervals. Thus the a_i in the theorem are derived from the widths,
not independently supplied or a conclusion disguised as a premise.

Additional exact bridges:

* `actualAverage_eq`, `volume_actual_overlap_coordinate`,
  `volume_actual_overlap`, `physicalMeasure_geometric`: genuine Cartesian
  boxes, translated boxes, Lebesgue product measure and exact intersections.
* `actual_rational_sup`: density of the rational parameter set.
* `actualCubeChain`, `actualCubeChain_width`, `paper_cube_sharp`,
  `actualAnisotropicChain`, `actualAnisotropicChain_shrink`: true examples
  with locally AC widths and their shrink limits.
* `actual_joint_loss_slope_law`, `actual_product_loss_law`,
  `integral_coord_borel_law`: joint law of the true overlap loss and all
  slope indicators, using independent actual exponential product measures
  and finite Bernoulli subset weights; all bounded Borel tests, not just
  moments or continuous tests.
* `tSum_primitive`, `pFun_primitive`, `piWeight_primitive`:
  exact interval primitive chain/product derivatives.
* `actual_occupation_primitive`, `expExpectation_insert`,
  `occupation_continuous_equality`, `occupationMeasure_le`, `occupationMeasure_eq`:
  actual Fubini and exponential IBP, affine probability dependence even for
  p=1, exact local primitive identity, true full-line limit, Borel measure
  domination via compact Urysohn tests and local-finiteness proof.
* `rawT_right_deriv_bound`, `actual_path_increment`,
  `exists_strict_crossing`, `actual_pointwise_band`: true raw-radius
  derivative bound, with the one-sided derivative at the isolated left
  slope boundary handled by changing the raw majorant at just one
  Lebesgue-null radius. Stieltjes substitution then handles even flat
  parameter intervals. Compact first/last crossing and IVT establish the
  open band without assuming any hitting-time hypothesis.

## Source edition

The locked TeX is the exact local accepted submission source from the
Hexagon-six submission record for 2612.07597v1. Its SHA-256 is
`fb0a14c72059e92befb08c2a01b32f2979b3e6af14cef9f256b06c364b024bf6`.
The upload source tree SHA-256 recorded at acceptance is
`52c2a52073f37908fba09b551326ef54d1b1e1fa42787d15a4507299c4aebc39`.
Anonymous src/pdf requests during the audit returned a sign-in page; we do
not claim to have independently downloaded the public PDF. The accepted
submission file, rather than any later or speculative edition, is the
statement source for this proof. The original manuscript was not modified.
