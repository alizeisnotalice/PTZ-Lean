import Caloric.ActualJointSlicedInterpolation

/-! A true parameterized incoming density (old clocks and parent
label) induces one jointly Borel output density under the same
fixed genuine positive joint measure. This avoids choosing a
separate RN representative for each old-clock realization.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

variable {W X Y:Type*}[MeasurableSpace W][MeasurableSpace X][MeasurableSpace Y]
  [StandardBorelSpace X][Nonempty X]

theorem jointConditionalAction_family_measurable
    (ρ:Measure (Y×X))[IsFiniteMeasure ρ]
    {a:Y→ℝ≥0∞}(ha:Measurable a){f:W×X→ℝ≥0∞}(hf:Measurable f):
    Measurable (fun v:W×Y=>jointConditionalAction ρ a (fun x=>f (v.1,x)) v.2):=by
  let K:Kernel (W×Y) X:=ρ.condKernel.comap Prod.snd measurable_snd
  let Q:((W×Y)×X)→ℝ≥0∞:=fun v=>f (v.1.1,v.2)
  have hQ:Measurable Q:=hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have hK:Measurable (fun v:W×Y=>∫⁻x,Q (v,x)∂K v):=hQ.lintegral_kernel_prod_right'
  exact (ha.comp measurable_snd).mul hK

theorem jointSlicedAction_family_measurable (ρ:Measure (Y×X))(B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)]
    (hB:∀i,MeasurableSet (B i)){a:Y→ℝ≥0∞}(ha:Measurable a)
    {f:W×X→ℝ≥0∞}(hf:Measurable f):
    Measurable (fun v:W×Y=>jointSlicedAction ρ B a (fun x=>f (v.1,x)) v.2):=by
  unfold jointSlicedAction
  exact Measurable.tsum fun i=>jointConditionalAction_family_measurable
    (jointOutputSlice ρ B i) (ha.indicator (hB i)) hf

/-- Genuine positive joint law extended by an arbitrary old-data
measure. The old data are retained in the output, not averaged
away or assumed constant. -/
def actualFamilyWeightedOutput (μ:Measure W)(ρ:Measure (Y×X))
    (f:W×X→ℝ≥0∞):Measure (W×Y):=
  Measure.map (fun v:W×(Y×X)=>(v.1,v.2.1))
    ((μ.prod ρ).withDensity (fun v=>f (v.1,v.2.2)))

theorem actualFamilyWeightedOutput_test
    (μ:Measure W)(ρ:Measure (Y×X))[SFinite ρ]
    (f:W×X→ℝ≥0∞)(hf:Measurable f)
    (H:W×Y→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂actualFamilyWeightedOutput μ ρ f)=
      ∫⁻w,∫⁻y,H (w,y)∂Measure.map Prod.fst (ρ.withDensity (fun z=>f (w,z.2)))∂μ:=by
  let Ymap:W×(Y×X)→W×Y:=fun v=>(v.1,v.2.1)
  let Xmap:W×(Y×X)→W×X:=fun v=>(v.1,v.2.2)
  have hY:Measurable Ymap:=measurable_fst.prodMk measurable_snd.fst
  have hX:Measurable Xmap:=measurable_fst.prodMk measurable_snd.snd
  unfold actualFamilyWeightedOutput
  rw [lintegral_map hH hY]
  change (∫⁻v,(H∘Ymap) v∂(μ.prod ρ).withDensity (f∘Xmap))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp hX) (hH.comp hY)]
  let F:W×(Y×X)→ℝ≥0∞:=fun v=>f (v.1,v.2.2)*H (v.1,v.2.1)
  have hF:Measurable F:=(hf.comp hX).mul (hH.comp hY)
  change (∫⁻v,F v∂μ.prod ρ)=_
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro w
  have hH':Measurable (fun y:Y=>H (w,y)):=hH.comp (measurable_const.prodMk measurable_id)
  have hf':Measurable (fun z:Y×X=>f (w,z.2)):=hf.comp (measurable_const.prodMk measurable_snd)
  have hG:Measurable (fun z:Y×X=>H (w,z.1)):=hH'.comp measurable_fst
  rw [lintegral_map hH' measurable_fst]
  exact (lintegral_withDensity_eq_lintegral_mul _ hf' hG).symm

/-- Explicit jointly measurable conditional output density of
a genuine parameterized weighted joint law; all singular
clock-diagonal atoms are kept inside the actual joint measure. -/
theorem actual_family_sliced_joint_density (μ:Measure W)(ρ:Measure (Y×X))[SFinite ρ]
    (ν:Measure Y)[SFinite ν](B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)]
    (hB:∀i,MeasurableSet (B i))(hDis:Pairwise (Disjoint on B))(hCover:⋃i,B i=univ)
    {a:Y→ℝ≥0∞}(ha:Measurable a)(hRow:ρ.fst=ν.withDensity a)
    {f:W×X→ℝ≥0∞}(hf:Measurable f):
    actualFamilyWeightedOutput μ ρ f=(μ.prod ν).withDensity
      (fun v=>jointSlicedAction ρ B a (fun x=>f (v.1,x)) v.2):=by
  let G:W×Y→ℝ≥0∞:=fun v=>jointSlicedAction ρ B a (fun x=>f (v.1,x)) v.2
  have hG:Measurable G:=jointSlicedAction_family_measurable ρ B hB ha hf
  apply Measure.ext_of_lintegral
  intro H hH
  rw [actualFamilyWeightedOutput_test μ ρ f hf H hH]
  change _=∫⁻z,H z∂(μ.prod ν).withDensity G
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hH,
    lintegral_prod _ (hG.mul hH).aemeasurable]
  apply lintegral_congr
  intro w
  let f':X→ℝ≥0∞:=fun x=>f (w,x)
  have hf':Measurable f':=hf.comp (measurable_const.prodMk measurable_id)
  have he:=actual_sliced_joint_density ρ ν B hB hDis hCover ha hRow hf'
  change (∫⁻y,H (w,y)∂Measure.map Prod.fst (ρ.withDensity (f'∘Prod.snd)))=_
  rw [he]
  exact lintegral_withDensity_eq_lintegral_mul _
    (hG.comp (measurable_const.prodMk measurable_id))
    (hH.comp (measurable_const.prodMk measurable_id))

end Caloric.Actual
