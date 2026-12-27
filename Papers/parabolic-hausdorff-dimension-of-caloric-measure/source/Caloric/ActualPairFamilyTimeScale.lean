import Caloric.ActualPairFamilyEnergy
import Caloric.ActualRenewalClockProductScale

/-! Exact q-energy under a shared positive physical time scale,
with arbitrary earlier data retained. Applied to any time input
family, including whole normalized sibling parents. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 850000
variable {W:Type*}[MeasurableSpace W]

def actualFamilyTimeNormalize (d:ℝ≥0)(f:W×ℝ→ℝ≥0∞)(v:W×ℝ):ℝ≥0∞:=
  (d:ℝ≥0∞)*f (v.1,(d:ℝ)*v.2)

theorem actualFamilyTimeNormalize_measurable (d:ℝ≥0){f:W×ℝ→ℝ≥0∞}(hf:Measurable f):
    Measurable (actualFamilyTimeNormalize d f):=
  measurable_const.mul (hf.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))

theorem actualFamilyTimeNormalize_add (d:ℝ≥0)(f g:W×ℝ→ℝ≥0∞):
    actualFamilyTimeNormalize d (f+g)=actualFamilyTimeNormalize d f+actualFamilyTimeNormalize d g:=by
  funext v
  exact mul_add _ _ _

theorem actualFamilyTimeNormalize_energy (μ:Measure W){d:ℝ≥0}(hd:0<d)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f){q:ℝ}(hq:1≤q):
    (∫⁻v,(actualFamilyTimeNormalize d f v)^q∂μ.prod (volume:Measure ℝ))=
      (d:ℝ≥0∞)^(q-1)*∫⁻v,(f v)^q∂μ.prod (volume:Measure ℝ):=by
  let F:W×ℝ→ℝ≥0∞:=actualFamilyTimeNormalize d f
  let c:ℝ≥0∞:=(d:ℝ≥0∞)^(q-1)
  have hF:Measurable F:=actualFamilyTimeNormalize_measurable d hf
  change (∫⁻v,(F v)^q∂μ.prod (volume:Measure ℝ))=c*∫⁻v,(f v)^q∂μ.prod (volume:Measure ℝ)
  rw [lintegral_prod _ (hF.pow_const q).aemeasurable,lintegral_prod _ (hf.pow_const q).aemeasurable,
    ←lintegral_const_mul _ (hf.pow_const q).lintegral_prod_right']
  apply lintegral_congr
  intro w
  let g:ℝ→ℝ≥0∞:=fun s=>f (w,s)
  have hg:Measurable g:=hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻u,((d:ℝ≥0∞)*g ((d:ℝ)*u))^q∂volume)=c*∫⁻s,(g s)^q∂volume
  exact actual_time_normalize_energy hd g hg hq

def actualFamilyPairTimeNormalize (d:ℝ≥0)(f:W×PairOutput→ℝ≥0∞)(v:W×PairOutput):ℝ≥0∞:=
  (d:ℝ≥0∞)*f (v.1,(v.2.1,(d:ℝ)*v.2.2))

theorem actualFamilyPairTimeNormalize_measurable (d:ℝ≥0){f:W×PairOutput→ℝ≥0∞}(hf:Measurable f):
    Measurable (actualFamilyPairTimeNormalize d f):=
  measurable_const.mul (hf.comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk (measurable_const.mul measurable_snd.snd))))

theorem actualPairTimeNormalize_energy {d:ℝ≥0}(hd:0<d)
    {f:PairOutput→ℝ≥0∞}(hf:Measurable f){q:ℝ}(hq:1≤q):
    (∫⁻v,((d:ℝ≥0∞)*f (v.1,(d:ℝ)*v.2))^q∂pairOutputReference)=
      (d:ℝ≥0∞)^(q-1)*∫⁻v,(f v)^q∂pairOutputReference:=
  actualFamilyTimeNormalize_energy renewalClockMeasure hd hf hq

theorem actualFamilyPairTimeNormalize_energy (μ:Measure W){d:ℝ≥0}(hd:0<d)
    {f:W×PairOutput→ℝ≥0∞}(hf:Measurable f){q:ℝ}(hq:1≤q):
    (∫⁻v,(actualFamilyPairTimeNormalize d f v)^q∂μ.prod pairOutputReference)=
      (d:ℝ≥0∞)^(q-1)*∫⁻v,(f v)^q∂μ.prod pairOutputReference:=by
  letI:SFinite pairOutputReference:=by unfold pairOutputReference;infer_instance
  let F:=actualFamilyPairTimeNormalize d f
  let c:ℝ≥0∞:=(d:ℝ≥0∞)^(q-1)
  have hF:Measurable F:=actualFamilyPairTimeNormalize_measurable d hf
  change (∫⁻v,(F v)^q∂μ.prod pairOutputReference)=c*∫⁻v,(f v)^q∂μ.prod pairOutputReference
  rw [lintegral_prod _ (hF.pow_const q).aemeasurable,lintegral_prod _ (hf.pow_const q).aemeasurable,
    ←lintegral_const_mul _ (hf.pow_const q).lintegral_prod_right']
  apply lintegral_congr
  intro w
  let g:PairOutput→ℝ≥0∞:=fun y=>f (w,y)
  have hg:Measurable g:=hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻v,((d:ℝ≥0∞)*g (v.1,(d:ℝ)*v.2))^q∂pairOutputReference)=
    c*∫⁻v,(g v)^q∂pairOutputReference
  exact actualPairTimeNormalize_energy hd hg hq

end Caloric.Actual
