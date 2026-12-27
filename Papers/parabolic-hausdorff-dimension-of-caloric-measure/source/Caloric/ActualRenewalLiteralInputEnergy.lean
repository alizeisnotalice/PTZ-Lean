import Caloric.ActualRenewalLiteralGroups
import Caloric.ActualRenewalMixedLabelInput

/-! Actual true physical group restrictions have the same label
time law, only because previous hits lie in the carrier. The
ambient total label preimage MUST NOT replace the actual group
for conditional spatial support. The old-data canonical density
equals the genuine label density a.e. at each good environment.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

variable {W:Type*}[MeasurableSpace W]

def renewalLiteralGroupedKernel {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (κ:Kernel W (ℝ×ℝ))(e:Fin k→Bool):Kernel W (ℝ×ℝ):=
  κ.restrict (MeasurableSet.univ.prod (renewalLiteralGroup_measurable hρ hρ1 e))

instance {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ](e:Fin k→Bool):
    IsFiniteKernel (renewalLiteralGroupedKernel hρ hρ1 κ e):=by
  unfold renewalLiteralGroupedKernel;infer_instance

theorem renewalLiteralGroupedKernel_label_eq {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))
    (κ:Kernel W (ℝ×ℝ))(hS:∀w,∀ᵐz∂κ w,z.2∈renewalScalarCarrier (renewalPhysicalCantor ρ))
    (e:Fin k→Bool):
    renewalLiteralGroupedKernel hρ (by linarith) κ e=
      κ.restrict (MeasurableSet.univ.prod ((renewalPhysicalCantorLabel_measurable hρ hρ3 d)
        (measurableSet_singleton e))) :=by
  ext w S hS'
  have hEq:((univ:Set ℝ)×ˢrenewalLiteralGroup ρ e)=ᵐ[κ w]
      univ×ˢ((renewalPhysicalCantorLabel ρ d) ⁻¹' {e}) :=by
    filter_upwards [hS w] with z hz
    change (z∈(univ:Set ℝ)×ˢrenewalLiteralGroup ρ e)↔
      (z∈univ×ˢ((renewalPhysicalCantorLabel ρ d) ⁻¹' {e}))
    rw [renewalLiteralGroup_label_relative hρ hρ3 hd e]
    simp [hz]
  unfold renewalLiteralGroupedKernel
  rw [Kernel.restrict_apply,Kernel.restrict_apply,Measure.restrict_congr_set hEq]

/-- The actual physical group's time marginal equals the
canonical label-time kernel, including all time atoms. -/
theorem renewalLiteralGrouped_time_label {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))
    (κ:Kernel W (ℝ×ℝ))(hS:∀w,∀ᵐz∂κ w,z.2∈renewalScalarCarrier (renewalPhysicalCantor ρ))
    (e:Fin k→Bool)(w:W):
    (renewalLiteralGroupedKernel hρ (by linarith) κ e w).fst=
      actualLabelTimeKernel (actualLocationLabelKernel κ (renewalPhysicalCantorLabel ρ d)) e w:=by
  rw [renewalLiteralGroupedKernel_label_eq hρ hρ3 hd κ hS e]
  exact ((actualLocationLabelKernel_slice κ _ (renewalPhysicalCantorLabel_measurable hρ hρ3 d) w e).trans
    (Kernel.fst_apply _ _)).symm

theorem renewalLiteralGrouped_support {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (κ:Kernel W (ℝ×ℝ))(e:Fin k→Bool)(w:W):
    renewalLiteralGroupedKernel hρ hρ1 κ e w (univ×ˢ(renewalLiteralGroup ρ e)ᶜ)=0:=by
  rw [renewalLiteralGroupedKernel,Kernel.restrict_apply,Measure.restrict_apply
    (MeasurableSet.univ.prod (renewalLiteralGroup_measurable hρ hρ1 e).compl)]
  rw [show (univ×ˢ(renewalLiteralGroup ρ e)ᶜ:Set (ℝ×ℝ))∩(univ×ˢrenewalLiteralGroup ρ e)=∅ by ext z;simp,measure_empty]

theorem renewalLiteralInput_canonical_ae {n k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ]
    (hS:∀w,∀ᵐz∂κ w,z.2∈renewalScalarCarrier (renewalPhysicalCantor ρ))
    (r:Fin (n+1)→ℝ)(w:RenewalFamily (n+1))
    (hAC:(κ (renewalForgetNewest w)).fst≪(volume:Measure ℝ))
    (hClosed:∀ᵐt∂(κ (renewalForgetNewest w)).fst,renewalOlderAllClosed r (w,t))
    (e:Fin k→Bool):
    (fun t=>renewalOlderInputDensity r (renewalLiteralGroupedKernel hρ (by linarith) κ e) (w,t))=ᵐ[volume]
      (fun t=>actualLabelTimeDensity (actualLocationLabelKernel κ (renewalPhysicalCantorLabel ρ d))
        (renewalForgetNewest w,t,e)):=by
  let ν:=renewalLiteralGroupedKernel hρ (by linarith:ρ<1) κ e
  let g:=renewalForgetNewest w
  have hLE:(ν g).fst≤(κ g).fst:=by
    unfold ν renewalLiteralGroupedKernel
    rw [Kernel.restrict_apply]
    exact Measure.map_mono Measure.restrict_le_self measurable_fst
  have hν:(ν g).fst≪(volume:Measure ℝ):=hLE.absolutelyContinuous.trans hAC
  have hC:∀ᵐt∂(ν g).fst,renewalOlderAllClosed r (w,t):=hLE.absolutelyContinuous.ae_le hClosed
  have hTime:=renewalOlderInputDensity_law r ν w hν hC
  let label:ℝ→Fin k→Bool:=renewalPhysicalCantorLabel ρ d
  have hl:Measurable label:=renewalPhysicalCantorLabel_measurable hρ hρ3 d
  have hLabel:(actualLocationLabelKernel κ label).fst g≪(volume:Measure ℝ):=by
    rwa [actualLocationLabelKernel_time_marginal κ label hl g,renewalTimeMarginal_apply]
  have hSlice:(ν g).fst=actualLabelTimeKernel (actualLocationLabelKernel κ label) e g:=
    renewalLiteralGrouped_time_label hρ hρ3 hd κ hS e g
  have he:(volume:Measure ℝ).withDensity (fun t=>renewalOlderInputDensity r ν (w,t))=
      volume.withDensity (fun t=>actualLabelTimeDensity (actualLocationLabelKernel κ label) (g,t,e)):=
    hTime.trans (hSlice.trans (actualLabelTimeDensity_slice _ _ hLabel _))
  have hf:Measurable (fun t=>renewalOlderInputDensity r ν (w,t)):=
    (renewalOlderInputDensity_measurable r ν).comp (measurable_const.prodMk measurable_id)
  have hg:Measurable (fun t=>actualLabelTimeDensity (actualLocationLabelKernel κ label) (g,t,e)):=
    (actualLabelTimeDensity_measurable _).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable).mp he

end Caloric.Actual
