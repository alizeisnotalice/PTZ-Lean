import Caloric.ActualJointFamilyDensity
import Caloric.ActualPairLemmaSix

/-! Literal isolated sibling-pair contraction conditioned on the
whole older clock family and parent label. The actual physical
pair joint measure (whose pure unit row derives from
actual_pair_full_pure_output) is used at each independent old
realization. A single jointly Borel density avoids any selection
of separately chosen Radon--Nikodym representatives. Source-only
until primary ActualPairLemmaSix is verified. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 950000

variable {W:Type*}[MeasurableSpace W]

def pairFamilyPureDensity (side:Bool)(f:W×ℝ→ℝ≥0∞)(v:W×PairOutput):ℝ≥0∞:=
  pairPureAction side (fun s=>f (v.1,s)) v.2

theorem pairFamilyPureDensity_measurable (side:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f):Measurable (pairFamilyPureDensity side f):=
  jointSlicedAction_family_measurable (pairGlobalJoint false side) pairGlobalSlice
    pairGlobalSlice_measurable (pairGlobalRowDensity_measurable side) hf

def pairFamilySplitDensity (side:Bool)(f g:W×ℝ→ℝ≥0∞)(v:W×PairOutput):ℝ≥0∞:=
  pairFamilyPureDensity side f v+pairFamilyPureDensity (!side) g v

theorem pairFamilySplitDensity_measurable (side:Bool)
    {f g:W×ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    Measurable (pairFamilySplitDensity side f g):=
  (pairFamilyPureDensity_measurable side hf).add (pairFamilyPureDensity_measurable (!side) hg)

theorem pairFamilyPure_actual_density (μ:Measure W)(side:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f):
    actualFamilyWeightedOutput μ (pairGlobalJoint false side) f=
      (μ.prod pairOutputReference).withDensity (pairFamilyPureDensity side f):=by
  letI:SFinite (pairGlobalJoint false side):=by unfold pairGlobalJoint;infer_instance
  letI:SFinite pairOutputReference:=by unfold pairOutputReference;infer_instance
  exact actual_family_sliced_joint_density μ (pairGlobalJoint false side) pairOutputReference
    pairGlobalSlice pairGlobalSlice_measurable pairGlobalSlice_disjoint pairGlobalSlice_cover
    (pairGlobalRowDensity_measurable side) (pairGlobalJoint_row side) hf

theorem pairFamilyLeft_actual_density (μ:Measure W)(side:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f):
    actualFamilyWeightedOutput μ (pairGlobalJoint true side) f=
      (μ.prod pairOutputReference).withDensity (pairFamilyPureDensity (!side) f):=by
  letI:SFinite (pairGlobalJoint true side):=by unfold pairGlobalJoint;infer_instance
  letI:SFinite pairOutputReference:=by unfold pairOutputReference;infer_instance
  let G:=pairFamilyPureDensity (!side) f
  have hG:Measurable G:=pairFamilyPureDensity_measurable (!side) hf
  apply Measure.ext_of_lintegral
  intro H hH
  rw [actualFamilyWeightedOutput_test μ _ f hf H hH]
  change _=∫⁻z,H z∂(μ.prod pairOutputReference).withDensity G
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hH,lintegral_prod _ (hG.mul hH).aemeasurable]
  apply lintegral_congr
  intro w
  let f':ℝ→ℝ≥0∞:=fun s=>f (w,s)
  have hf':Measurable f':=hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻y,H (w,y)∂Measure.map Prod.fst
      ((pairGlobalJoint true side).withDensity (f'∘Prod.snd)))=_
  rw [pairLeftAction_actual_density side hf']
  exact lintegral_withDensity_eq_lintegral_mul _
    (hG.comp (measurable_const.prodMk measurable_id))
    (hH.comp (measurable_const.prodMk measurable_id))

/-- The actual two sibling initial representatives, and a
joint old-clock dependent pair of densities, generate this exact
family output law for each real sibling label. -/
theorem pairFamilySplit_actual_density (μ:Measure W)(side:Bool)
    {f g:W×ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    actualFamilyWeightedOutput μ (pairGlobalJoint false side) f+
      actualFamilyWeightedOutput μ (pairGlobalJoint true side) g=
      (μ.prod pairOutputReference).withDensity (pairFamilySplitDensity side f g):=by
  rw [pairFamilyPure_actual_density μ side hf,pairFamilyLeft_actual_density μ side hg]
  exact (withDensity_add_left (pairFamilyPureDensity_measurable side hf) _).symm

end Caloric.Actual
