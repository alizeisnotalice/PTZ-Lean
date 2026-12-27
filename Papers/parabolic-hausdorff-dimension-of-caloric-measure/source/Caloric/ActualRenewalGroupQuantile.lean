import Caloric.ActualRenewalQuantile
import Caloric.ActualRenewalGroupRetract

/-! Group-valued representative of the actual uniform quantile.
Even on exceptional uniforms/future-null kernel inputs a fixed
point in the specified group is used. The entire genuine location
law is preserved if it was already supported in the group, as
proved from the actual conditional RN/Stieltjes law. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 550000

variable {W:Type*}[MeasurableSpace W]

def renewalKernelGroupQuantile (κ:Kernel W ℝ)(G:Set ℝ)(x₀:ℝ)(v:W×ℝ):ℝ:=
  renewalGroupRetract G x₀ (renewalKernelQuantile κ v)

theorem renewalKernelGroupQuantile_measurable (κ:Kernel W ℝ)[IsMarkovKernel κ]
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ):
    Measurable (renewalKernelGroupQuantile κ G x₀):=
  (renewalGroupRetract_measurable hG x₀).comp (renewalKernelQuantile_measurable κ)

theorem renewalKernelGroupQuantile_mem (κ:Kernel W ℝ)
    {G:Set ℝ}{x₀:ℝ}(hx₀:x₀∈G)(v:W×ℝ):
    renewalKernelGroupQuantile κ G x₀ v∈G:=
  renewalGroupRetract_mem hx₀ _

theorem renewalKernelGroupQuantile_law (κ:Kernel W ℝ)[IsMarkovKernel κ]
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)(w:W)(hSupp:κ w Gᶜ=0):
    Measure.map (fun u=>renewalKernelGroupQuantile κ G x₀ (w,u))
      renewalUnitUniform=κ w:=by
  have hQ:Measurable (fun u=>renewalKernelQuantile κ (w,u)):=
    (renewalKernelQuantile_measurable κ).comp (measurable_const.prodMk measurable_id)
  have he:renewalGroupRetract G x₀=ᵐ[κ w] id:=by
    have hAE:∀ᵐx∂κ w,x∈G:=ae_iff.mpr hSupp
    filter_upwards [hAE] with x hx
    simp [renewalGroupRetract,hx]
  change Measure.map (renewalGroupRetract G x₀ ∘ (fun u=>renewalKernelQuantile κ (w,u)))
      renewalUnitUniform=κ w
  rw [←Measure.map_map (renewalGroupRetract_measurable hG x₀) hQ,
    renewalKernelQuantile_law κ w,Measure.map_congr he,Measure.map_id]

theorem renewalMeasureGroupQuantile_past (m:MeasurableSpace W)
    (K:W→Measure ℝ)(hK:Measurable[m] K)(hP:∀w,IsProbabilityMeasure (K w))
    {G:Set ℝ}(hG:MeasurableSet G)(x₀ u:ℝ):
    Measurable[m] (fun w=>renewalGroupRetract G x₀ (renewalMeasureQuantile (K w) u)):=
  (renewalGroupRetract_measurable hG x₀).comp (renewalMeasureQuantile_past m K hK hP u)

end Caloric.Actual
