import Caloric.ActualRenewalActiveMeasure
import Caloric.ActualRenewalNormalizedLabelKernel
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000
variable {I:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I]

/-- Exact label-dependent source weight conversion; countable
labels are integrated without additional cardinality factors. -/
theorem renewalNormalizedLabelWeight_energy {n m:ℕ}(hm:m≤n){d:ℝ≥0}(hd:0<d)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f)
    (hInd:∀i,renewalNewestIndependent (fun v=>f (v,i)))(w₀:RenewalPhase){q:ℝ}(hq:1≤q):
    (∫⁻p,∫⁻i,∫⁻g,∫⁻u,(renewalNormalizedLabelWeight hm d f p w₀ (g,u,i))^q∂volume
      ∂renewalEnvironment (n-m)∂Measure.count∂renewalEnvironment m)=
      (d:ℝ≥0∞)^(q-1)*
        ∫⁻z,(f z)^q∂(renewalParameterLaw n).prod (Measure.count:Measure I):=by
  letI:SFinite (renewalParameterLaw n):=by unfold renewalParameterLaw;infer_instance
  let c:ℝ≥0∞:=(d:ℝ≥0∞)^(q-1)
  let F(i:I)(p:RenewalFamily m):ℝ≥0∞:=
    ∫⁻g,∫⁻u,(renewalNormalizedInputWeight hm d (fun z=>f (z,i)) p w₀ (g,u))^q∂volume
      ∂renewalEnvironment (n-m)
  have hF(i:I):Measurable (F i):=by
    let G:RenewalFamily m×(RenewalFamily (n-m)×ℝ)→ℝ≥0∞:=fun v=>
      renewalNormalizedInputWeight hm d (fun z=>f (z,i)) v.1 w₀ v.2
    have hG:Measurable G:=by
      unfold G renewalNormalizedInputWeight
      let T:RenewalFamily m×(RenewalFamily (n-m)×ℝ)→RenewalFamily m×RenewalFamily (n+1-m):=
        fun v=>(v.1,renewalExtendActiveTail hm v.2.1 w₀)
      have hT:Measurable T:=measurable_fst.prodMk
        ((renewalExtendActiveTail_measurable hm).comp (measurable_snd.fst.prodMk measurable_const))
      exact measurable_const.mul ((hf.comp (measurable_id.prodMk measurable_const)).comp
        ((((renewalPrefixTailJoin hm).measurable.comp hT)).prodMk (measurable_const.mul measurable_snd.snd)))
    have h:=((hG.pow_const q).lintegral_prod_right'
      (ν:=(renewalEnvironment (n-m)).prod (volume:Measure ℝ)))
    have hEq:(fun p=>∫⁻v,(G (p,v))^q∂(renewalEnvironment (n-m)).prod (volume:Measure ℝ))=F i:=by
      funext p
      exact lintegral_prod _ (((hG.pow_const q).comp (measurable_const.prodMk measurable_id)).aemeasurable)
    rwa [hEq] at h
  change (∫⁻p,∫⁻i,F i p∂Measure.count∂renewalEnvironment m)=_
  simp_rw [lintegral_count]
  rw [lintegral_tsum (fun i=>(hF i).aemeasurable)]
  calc
    _=∑'i,c*(∫⁻z,(f (z,i))^q∂renewalParameterLaw n):=by
      congr 1
      funext i
      exact renewalNormalizedInputWeight_energy hm hd _ (hf.comp (measurable_id.prodMk measurable_const))
        (hInd i) w₀ hq
    _=_:=by rw [ENNReal.tsum_mul_left,lintegral_prod_symm' _ (hf.pow_const q),lintegral_count]

end Caloric.Actual
