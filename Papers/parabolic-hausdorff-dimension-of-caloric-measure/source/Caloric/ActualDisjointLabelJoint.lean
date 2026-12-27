import Caloric.ActualJointSlicedInterpolation
import Caloric.ActualFiberJointRowColumn

/-! Exact disjoint block aggregation of positive joints. Isolated
siblings are partitioned by their common parent word, and that
label is retained in BOTH input and output records. This removes
any factor equal to the number of parents from the true weighted
row/column estimate of the open-gated isolated pair operator.
Source-only, generic measure identity; the original physical
sibling law is connected separately. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000
variable {X Y I:Type*}[MeasurableSpace X][MeasurableSpace Y]
  [MeasurableSpace I][Countable I][MeasurableSingletonClass I]

def actualBlockJointEmbed (i:I)(z:Y×X):(Y×I)×(X×I):=
  ((z.1,i),(z.2,i))

theorem actualBlockJointEmbed_measurable(i:I):
    Measurable (actualBlockJointEmbed (X:=X) (Y:=Y) i):=
  (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)

def actualBlockJoint (R:I→Measure (Y×X)):Measure ((Y×I)×(X×I)):=
  Measure.sum (fun i=>Measure.map (actualBlockJointEmbed i) (R i))

def actualBlockRow (A:I→Y→ℝ≥0∞)(v:Y×I):ℝ≥0∞:=A v.2 v.1

theorem actualBlockRow_measurable {A:I→Y→ℝ≥0∞}(hA:∀i,Measurable (A i)):
    Measurable (actualBlockRow A):=by
  apply measurable_from_prod_countable_left
  intro i
  exact hA i

theorem actualBlockJoint_test (R:I→Measure (Y×X))
    {H:((Y×I)×(X×I))→ℝ≥0∞}(hH:Measurable H):
    (∫⁻v,H v∂actualBlockJoint R)=∑'i,∫⁻z,H (actualBlockJointEmbed i z)∂R i:=by
  rw [actualBlockJoint,lintegral_sum_measure]
  congr 1
  funext i
  exact lintegral_map hH (actualBlockJointEmbed_measurable i)

theorem actual_block_joint_row (R:I→Measure (Y×X))
    (ν:Measure Y)[SFinite ν]{A:I→Y→ℝ≥0∞}(hA:∀i,Measurable (A i))
    (hRow:∀i,(R i).fst≤ν.withDensity (A i)):
    (actualBlockJoint R).fst≤(ν.prod (Measure.count:Measure I)).withDensity (actualBlockRow A):=by
  have hB:=actualBlockRow_measurable hA
  have hTest(H:Y×I→ℝ≥0∞)(hH:Measurable H):
      (∫⁻y,H y∂(actualBlockJoint R).fst)≤
        ∫⁻y,H y∂(ν.prod (Measure.count:Measure I)).withDensity (actualBlockRow A):=by
    rw [Measure.fst,lintegral_map hH measurable_fst]
    change (∫⁻z,(H∘Prod.fst) z∂actualBlockJoint R)≤_
    rw [actualBlockJoint_test R (hH.comp measurable_fst),lintegral_withDensity_eq_lintegral_mul _ hB hH,
      lintegral_prod_symm' _ (hB.mul hH),lintegral_count]
    apply ENNReal.tsum_le_tsum
    intro i
    let F:Y→ℝ≥0∞:=fun y=>H (y,i)
    have hF:Measurable F:=hH.comp (measurable_id.prodMk measurable_const)
    change (∫⁻z,F z.1∂R i)≤∫⁻y,A i y*F y∂ν
    rw [←lintegral_map hF measurable_fst]
    change (∫⁻y,F y∂(R i).fst)≤_
    exact (lintegral_mono' (hRow i) le_rfl).trans_eq
      (lintegral_withDensity_eq_lintegral_mul _ (hA i) hF)
  apply Measure.le_iff.mpr
  intro E hE
  have h:=hTest (E.indicator (1:Y×I→ℝ≥0∞)) (measurable_const.indicator hE)
  rwa [lintegral_indicator_one hE,lintegral_indicator_one hE] at h

theorem actual_block_joint_column (R:I→Measure (Y×X))
    (μ:Measure X)[SFinite μ]{A:I→Y→ℝ≥0∞}(hA:∀i,Measurable (A i))
    {p:ℝ}(B:ℝ≥0∞)
    (hCol:∀i (f:X→ℝ≥0∞),Measurable f→
      (∫⁻z,(A i z.1)^(p-1)*f z.2∂R i)≤B*∫⁻x,f x∂μ)
    {f:X×I→ℝ≥0∞}(hf:Measurable f):
    (∫⁻z,(actualBlockRow A z.1)^(p-1)*f z.2∂actualBlockJoint R)≤
      B*(∫⁻x,f x∂μ.prod (Measure.count:Measure I)):=by
  have hA':Measurable (actualBlockRow A):=actualBlockRow_measurable hA
  have hF:Measurable (fun z:(Y×I)×(X×I)=>(actualBlockRow A z.1)^(p-1)*f z.2):=
    ((hA'.comp measurable_fst).pow_const _).mul (hf.comp measurable_snd)
  rw [actualBlockJoint_test R hF,lintegral_prod_symm' _ hf,lintegral_count,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  change (∫⁻z,(A i z.1)^(p-1)*f (z.2,i)∂R i)≤B*∫⁻x,f (x,i)∂μ
  exact hCol i _ (hf.comp (measurable_id.prodMk measurable_const))

end Caloric.Actual
