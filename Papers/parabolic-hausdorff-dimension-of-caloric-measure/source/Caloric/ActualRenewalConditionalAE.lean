import Caloric.ActualRenewalGroupLocation

/-! Important exact paper scope: the conditional time marginal need
only be absolutely continuous for almost every older-clock sample,
not all samples. The past-measurable canonical ratio/conditional
location is defined everywhere without a future-dependent null-set
patch. Its disintegration law is proved on each good sample
individually by comparison with the constant kernel and then
integrated over the actual environment measure. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

variable {W:Type*}[MeasurableSpace W]

theorem renewalRatLocationCDF_const_at (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (w:W)(t:ℝ):
    renewalRatLocationCDF (Kernel.const Unit (κ w)) ((),t)=
      renewalRatLocationCDF κ (w,t):=by
  funext q
  unfold renewalRatLocationCDF
  simp only [renewalLocationRestricted_apply,renewalTimeMarginal_apply,Kernel.const_apply]

theorem renewalCondLocation_const_at (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (w:W)(t:ℝ):
    renewalCondLocation (Kernel.const Unit (κ w)) ((),t)=renewalCondLocation κ (w,t):=by
  let C:=Kernel.const Unit (κ w)
  change (renewalCondLocationCDF C ((),t)).measure=(renewalCondLocationCDF κ (w,t)).measure
  unfold renewalCondLocationCDF
  apply congrArg (fun F:StieltjesFunction ℝ=>F.measure)
  rw [renewalStieltjes_through_id (renewalRatLocationCDF C) _ ((),t),
    renewalStieltjes_through_id (renewalRatLocationCDF κ) _ (w,t),
    renewalRatLocationCDF_const_at κ w t]

/-- Exact pointwise disintegration under AC of THIS actual sample's
time marginal; no global regularity requirement for all clocks. -/
theorem renewalCondLocation_disintegrates_at
    (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ](w:W)
    (hν:(κ w).fst≪(volume:Measure ℝ)):
    (κ.fst ⊗ₖ renewalCondLocation κ) w=κ w:=by
  let C:=Kernel.const Unit (κ w)
  have hc:∀u:Unit,(C u).fst≪(volume:Measure ℝ):=fun _=>hν
  have H:=congrArg (fun K:Kernel Unit (ℝ×ℝ)=>K ()) (renewalCondLocation_disintegrates C hc)
  ext S hS
  have h: (C.fst ⊗ₖ renewalCondLocation C) () S=κ w S:=
    congrArg (fun μ:Measure (ℝ×ℝ)=>μ S) H
  rw [Kernel.compProd_apply hS] at h
  rw [Kernel.compProd_apply hS]
  have he:∀t,renewalCondLocation C ((),t)=renewalCondLocation κ (w,t):=
    renewalCondLocation_const_at κ w
  have hM:C.fst ()=κ.fst w:=by
    simp [renewalTimeMarginal_apply,C,Kernel.const_apply]
  rw [hM] at h
  simpa only [he] using h

theorem renewalCondLocation_disintegrates_ae
    (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ](μ:Measure W)
    (hν:∀ᵐw∂μ,(κ w).fst≪(volume:Measure ℝ)):
    ∀ᵐw∂μ,(κ.fst ⊗ₖ renewalCondLocation κ) w=κ w:=
  hν.mono (fun w=>renewalCondLocation_disintegrates_at κ w)

/-- The fixed-group correction also respects exactly the same
individual good-sample disintegration. No modification selected
using the global exceptional set. -/
theorem renewalGroupLocation_disintegrates_at
    (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ](w:W)
    (hν:(κ w).fst≪(volume:Measure ℝ))
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)(hκ:κ w (univ×ˢ Gᶜ)=0):
    letI:IsMarkovKernel (renewalGroupLocation κ G x₀):=renewalGroupLocation_markov κ G hG x₀
    (κ.fst ⊗ₖ renewalGroupLocation κ G x₀) w=κ w:=by
  letI:IsMarkovKernel (renewalGroupLocation κ G x₀):=renewalGroupLocation_markov κ G hG x₀
  let C:=Kernel.const Unit (κ w)
  letI:IsMarkovKernel (renewalGroupLocation C G x₀):=renewalGroupLocation_markov C G hG x₀
  have hC:∀u:Unit,(C u).fst≪(volume:Measure ℝ):=fun _=>hν
  have hs:∀u:Unit,C u (univ×ˢ Gᶜ)=0:=fun _=>hκ
  have H:=congrArg (fun K:Kernel Unit (ℝ×ℝ)=>K ()) (renewalGroupLocation_disintegrates C hC hG x₀ hs)
  have he:∀t,renewalGroupLocation C G x₀ ((),t)=renewalGroupLocation κ G x₀ (w,t):=by
    intro t
    rw [renewalGroupLocation,renewalGroupLocation,
      Kernel.map_apply _ (renewalGroupRetract_measurable hG x₀),
      Kernel.map_apply _ (renewalGroupRetract_measurable hG x₀)]
    rw [renewalCondLocation_const_at κ w t]
  ext S hS
  have h: (C.fst ⊗ₖ renewalGroupLocation C G x₀) () S=κ w S:=
    congrArg (fun μ:Measure (ℝ×ℝ)=>μ S) H
  rw [Kernel.compProd_apply hS] at h
  rw [Kernel.compProd_apply hS]
  have hM:C.fst ()=κ.fst w:=by
    simp [renewalTimeMarginal_apply,C,Kernel.const_apply]
  rw [hM] at h
  simpa only [he] using h

theorem renewalGroupLocation_disintegrates_ae
    (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ](μ:Measure W)
    (hν:∀ᵐw∂μ,(κ w).fst≪(volume:Measure ℝ))
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)
    (hκ:∀ᵐw∂μ,κ w (univ×ˢ Gᶜ)=0):
    letI:IsMarkovKernel (renewalGroupLocation κ G x₀):=renewalGroupLocation_markov κ G hG x₀
    ∀ᵐw∂μ,(κ.fst ⊗ₖ renewalGroupLocation κ G x₀) w=κ w:=by
  filter_upwards [hν,hκ] with w hw hS
  exact renewalGroupLocation_disintegrates_at κ w hw hG x₀ hS

end Caloric.Actual
