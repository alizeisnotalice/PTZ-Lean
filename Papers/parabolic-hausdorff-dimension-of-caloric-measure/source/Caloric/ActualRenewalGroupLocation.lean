import Caloric.ActualRenewalConditionalLocation
import Caloric.ActualRenewalGroupRetract

/-! The source requires a fixed point *in the group* on inconsistent
inputs. The conditional CDF receiver normally defaults to a point
independent of G. We hence genuinely retract the location law to G
for every input. When the actual joint hit law is supported in G,
the projection leaves the disintegration unchanged. No choice of
future-dependent null modification is needed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 600000

variable {W:Type*}[MeasurableSpace W]

def renewalGroupLocation (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (G:Set ℝ)(x₀:ℝ):Kernel (W×ℝ) ℝ:=(renewalCondLocation κ).map (renewalGroupRetract G x₀)

theorem renewalGroupLocation_markov (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ](G:Set ℝ)(hG:MeasurableSet G)(x₀:ℝ):IsMarkovKernel (renewalGroupLocation κ G x₀):=by
  unfold renewalGroupLocation
  exact Kernel.IsMarkovKernel.map _ (renewalGroupRetract_measurable hG x₀)

theorem renewalGroupLocation_support (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    {G:Set ℝ}(hG:MeasurableSet G){x₀:ℝ}(hx₀:x₀∈G)(v:W×ℝ):
    renewalGroupLocation κ G x₀ v G=1:=by
  rw [renewalGroupLocation,Kernel.map_apply' _ (renewalGroupRetract_measurable hG x₀) _ hG]
  have he:renewalGroupRetract G x₀ ⁻¹' G=univ:=by
    ext x
    simp only [mem_preimage,mem_univ,iff_true]
    exact renewalGroupRetract_mem hx₀ x
  rw [he,measure_univ]

/-- The original conditional probability assigns no mass outside G
at time-marginal-a.e. point, by actual disintegration of the source's
full hit measure (not an assumed support of conditional samples). -/
theorem renewalCondLocation_ae_support (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (hν:∀w,(κ w).fst≪(volume:Measure ℝ))
    {G:Set ℝ}(hG:MeasurableSet G)(w:W)
    (hκ:κ w (univ×ˢ Gᶜ)=0):
    ∀ᵐt∂κ.fst w,renewalCondLocation κ (w,t) Gᶜ=0:=by
  have h:=renewalCondLocation_disintegrates κ hν
  have hEq: (∫⁻t,renewalCondLocation κ (w,t) Gᶜ ∂κ.fst w)=0:=by
    rw [←h,Kernel.compProd_apply (MeasurableSet.univ.prod hG.compl)] at hκ
    simpa only [Set.mk_preimage_prod_right (Set.mem_univ _)] using hκ
  exact (lintegral_eq_zero_iff ((Kernel.measurable_coe _ hG.compl).comp
    (measurable_const.prodMk measurable_id))).mp hEq

theorem renewalGroupLocation_ae_eq (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (hν:∀w,(κ w).fst≪(volume:Measure ℝ))
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)(w:W)
    (hκ:κ w (univ×ˢ Gᶜ)=0):
    (fun t=>renewalGroupLocation κ G x₀ (w,t))=ᵐ[κ.fst w]
      (fun t=>renewalCondLocation κ (w,t)):=by
  filter_upwards [renewalCondLocation_ae_support κ hν hG w hκ] with t ht
  rw [renewalGroupLocation,Kernel.map_apply _ (renewalGroupRetract_measurable hG x₀)]
  have hGae:∀ᵐx∂renewalCondLocation κ (w,t),x∈G:=by
    exact ae_iff.mpr ht
  have he:renewalGroupRetract G x₀=ᵐ[renewalCondLocation κ (w,t)] id:=by
    filter_upwards [hGae] with x hx
    simp [renewalGroupRetract,hx]
  rw [Measure.map_congr he,Measure.map_id]

/-- Group-valued location kernels preserve the WHOLE exact joint
law, not just spatial marginal or one half-line. -/
theorem renewalGroupLocation_disintegrates (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (hν:∀w,(κ w).fst≪(volume:Measure ℝ))
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)
    (hκ:∀w,κ w (univ×ˢ Gᶜ)=0):
    κ.fst ⊗ₖ renewalGroupLocation κ G x₀=κ:=by
  haveI:IsMarkovKernel (renewalGroupLocation κ G x₀):=
    renewalGroupLocation_markov κ G hG x₀
  calc
    _=κ.fst ⊗ₖ renewalCondLocation κ:=by
      ext w s hs
      rw [Kernel.compProd_apply hs,Kernel.compProd_apply hs]
      apply lintegral_congr_ae
      filter_upwards [renewalGroupLocation_ae_eq κ hν hG x₀ w (hκ w)] with t ht
      rw [ht]
    _=κ:=renewalCondLocation_disintegrates κ hν

theorem adaptedGroupLocation_past (ℱ:Filtration ℝ (inferInstance:MeasurableSpace W))
    (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)
    (hT:∀t,Measurable[ℱ t] (fun w=>κ.fst w (Iic t)))
    (hQ:∀q:ℚ,∀t,Measurable[ℱ t] (fun w=>renewalLocationRestricted κ q w (Iic t)))(t:ℝ):
    Measurable[ℱ t] (fun w=>renewalGroupLocation κ G x₀ (w,t)):=by
  have h:= (Measure.measurable_map _ (renewalGroupRetract_measurable hG x₀)).comp
    (adaptedCondLocation_past ℱ κ hT hQ t)
  simp_rw [renewalGroupLocation,Kernel.map_apply _ (renewalGroupRetract_measurable hG x₀)]
  exact h

end Caloric.Actual
