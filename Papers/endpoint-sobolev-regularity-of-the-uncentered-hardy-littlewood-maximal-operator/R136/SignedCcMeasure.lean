import R136.SignedCcPositive
import R136.BVLevelLocality
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported CompactlySupportedContinuousMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma positive_rieszMeasure_univ_le {d:ℕ} (P:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ)
    (hP:∀ f,0≤f→0≤P f) {C:ℝ} (hBound:∀ f:C_c(BVSpace d,ℝ),(∀ x,0≤f x ∧ f x≤1)→P f≤C):
    RealRMK.rieszMeasure hP univ≤ENNReal.ofReal C:=by
  let μ:=RealRMK.rieszMeasure hP
  change μ univ≤_
  haveI:Measure.Regular μ:=by unfold μ RealRMK.rieszMeasure;infer_instance
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  refine iSup_le (fun K=>iSup_le (fun hKU=>iSup_le (fun hK=>?_)))
  obtain ⟨f,hf,hfc,hfs,hf01,hf1⟩:=compact_smooth_cutoff hK isOpen_univ hKU
  let g:C_c(BVSpace d,ℝ):=⟨⟨f,hf.continuous⟩,hfc⟩
  exact (RealRMK.rieszMeasure_le_of_eq_one hP (f:=g) (fun x=>(hf01 x).1) hK hf1).trans
    (ENNReal.ofReal_le_ofReal (hBound g hf01))

/-- A bounded signed compact-test functional is actually represented by the
difference of two finite positive regular Borel measures. -/
theorem signedCc_measure_representation {d:ℕ} (L:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ)
    {C:ℝ} (hC:0≤C) (hL:CcSupBound L C):
    ∃ μp μm:Measure (BVSpace d),μp univ≤ENNReal.ofReal C ∧ μm univ≤ENNReal.ofReal (2*C) ∧
      ∀ f:C_c(BVSpace d,ℝ),L f=(∫ x,f x ∂μp)-(∫ x,f x ∂μm):=by
  let P:=CcPositivePart L hL
  let N:=P-L
  have hp:∀ f,0≤f→0≤P f:=CcPositivePart_pos L hL
  have hn:∀ f,0≤f→0≤N f:=CcNegativePart_pos L hL
  let μp:=RealRMK.rieszMeasure hp
  let μm:=RealRMK.rieszMeasure hn
  have hpb(f:C_c(BVSpace d,ℝ)) (h01:∀ x,0≤f x ∧ f x≤1):P f≤C:=by
    change CcPositivePart L hL f≤C
    rw [CcPositivePart_eq_aux L hL (show 0≤f from fun x=>(h01 x).1)]
    simpa only [mul_one] using CcPositiveAux_bound L hL (show 0≤f from fun x=>(h01 x).1) zero_le_one (fun x=>(h01 x).2)
  have hnb(f:C_c(BVSpace d,ℝ)) (h01:∀ x,0≤f x ∧ f x≤1):N f≤2*C:=by
    change P f-L f≤2*C
    have H:=hL f 1 zero_le_one (fun x=>by rw [abs_of_nonneg (h01 x).1];exact (h01 x).2)
    rw [mul_one] at H
    linarith [hpb f h01,neg_abs_le (L f)]
  refine ⟨μp,μm,positive_rieszMeasure_univ_le P hp hpb,positive_rieszMeasure_univ_le N hn hnb,?_⟩
  intro f
  rw [RealRMK.integral_rieszMeasure hp,RealRMK.integral_rieszMeasure hn]
  change L f=P f-(P f-L f)
  ring

end
end R136
