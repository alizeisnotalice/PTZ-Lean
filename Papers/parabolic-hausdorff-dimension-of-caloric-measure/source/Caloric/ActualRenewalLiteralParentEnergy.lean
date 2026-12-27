import Caloric.ActualRenewalLiteralStages
import Caloric.ActualBinaryParentEnergy

/-! True source binary refinement of actual previous hit law.
The old parent label is exactly the prefix of the physical child
label on its actual carrier. The canonical OLD-only input density
for each group is the actual child time density. Thus the sum of
the two child input densities has exactly the old parent q-energy,
and the separate child q-energy is no greater. No invented input
energy hypothesis. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1100000

variable {W:Type*}[MeasurableSpace W]

def actualWordParent {k:ℕ}(e:Fin (k+1)→Bool):Fin k→Bool:=fun j=>e j.castSucc

theorem actualWordParent_measurable {k:ℕ}:Measurable (actualWordParent (k:=k)):=
  measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)

theorem actualWordParent_child {k:ℕ}(e:Fin k→Bool)(b:Bool):
    actualWordParent (actualCantorChild e b)=e:=by
  exact congrArg Prod.fst ((actualBinaryWordSplit k).apply_symm_apply (e,b))

def actualChildFiber {k:ℕ}(e:Fin k→Bool):
    (actualWordParent ⁻¹' ({e}:Set (Fin k→Bool)))≃Bool where
  toFun c:=c.val (Fin.last k)
  invFun b:=⟨actualCantorChild e b,actualWordParent_child e b⟩
  left_inv c:=by
    apply Subtype.ext
    have h:actualWordParent c.val=e:=c.property
    have hE:(actualBinaryWordSplit k) c.val=(e,c.val (Fin.last k)):=by
      exact Prod.ext h rfl
    have hh:=congrArg (actualBinaryWordSplit k).symm hE
    rw [(actualBinaryWordSplit k).symm_apply_apply] at hh
    exact hh.symm
  right_inv b:=congrArg Prod.snd ((actualBinaryWordSplit k).apply_symm_apply (e,b))

theorem renewalLiteralChildParentKernel {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d D:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^(k-1))(hD:Real.sqrt (D:ℝ)=ρ^k)
    (κ:Kernel W (ℝ×ℝ))(hS:∀w,∀ᵐz∂κ w,z.2∈renewalScalarCarrier (renewalPhysicalCantor ρ)):
    actualCoarseLabelKernel (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k+1) ρ D)) actualWordParent=
      actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ d):=by
  ext w S hS'
  let LC:ℝ×ℝ→ℝ×(Fin (k+1)→Bool):=fun z=>(z.1,renewalPhysicalCantorLabel ρ D z.2)
  let LP:ℝ×ℝ→ℝ×(Fin k→Bool):=fun z=>(z.1,renewalPhysicalCantorLabel ρ d z.2)
  let Q:ℝ×(Fin (k+1)→Bool)→ℝ×(Fin k→Bool):=fun z=>(z.1,actualWordParent z.2)
  have hLC:Measurable LC:=measurable_fst.prodMk
    ((renewalPhysicalCantorLabel_measurable hρ hρ3 D).comp measurable_snd)
  have hLP:Measurable LP:=measurable_fst.prodMk
    ((renewalPhysicalCantorLabel_measurable hρ hρ3 d).comp measurable_snd)
  have hQ:Measurable Q:=measurable_fst.prodMk (actualWordParent_measurable.comp measurable_snd)
  unfold actualCoarseLabelKernel actualLocationLabelKernel
  rw [Kernel.map_apply _ hQ,Kernel.map_apply _ hLC,Kernel.map_apply _ hLP,Measure.map_map hQ hLC]
  have hEq:Q ∘ LC=ᵐ[κ w]LP:=by
    filter_upwards [hS w] with z hz
    exact Prod.ext rfl (renewalPhysicalCantorLabel_parent hρ hρ3 hd hD hz).symm
  rw [Measure.map_congr hEq]

theorem renewalLiteralParentDensity_sum {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d D:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^(k-1))(hD:Real.sqrt (D:ℝ)=ρ^k)
    (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (hS:∀w,∀ᵐz∂κ w,z.2∈renewalScalarCarrier (renewalPhysicalCantor ρ))
    (w:W)(hAC:(κ w).fst≪(volume:Measure ℝ))(e:Fin k→Bool):
    (fun t=>actualLabelTimeDensity (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ d)) (w,t,e))
      =ᵐ[volume](fun t=>
        actualLabelTimeDensity (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k+1) ρ D)) (w,t,actualCantorChild e false)+
        actualLabelTimeDensity (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k+1) ρ D)) (w,t,actualCantorChild e true)):=by
  let J:=actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k+1) ρ D)
  have hAC':J.fst w≪(volume:Measure ℝ):=by
    rw [actualLocationLabelKernel_time_marginal _ _ (renewalPhysicalCantorLabel_measurable hρ hρ3 D) w,
      Kernel.fst_apply];exact hAC
  have h:=actualCoarseLabelDensity_sum_ae J actualWordParent actualWordParent_measurable w hAC' e
  rw [renewalLiteralChildParentKernel hρ hρ3 hd hD κ hS] at h
  filter_upwards [h] with t ht
  rw [ht]
  let F:(actualWordParent ⁻¹' ({e}:Set (Fin k→Bool)))→ℝ≥0∞:=fun c=>actualLabelTimeDensity J (w,t,c.val)
  change (∑'c,F c)=_
  rw [←(actualChildFiber e).symm.tsum_eq F,tsum_fintype,Fintype.sum_bool]
  exact add_comm _ _

theorem actualLiteralOldDensity_canonical {B n k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3){d:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^(k-1))
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)(w:RenewalFamily n)
    (hAC:(actualLiteralStageKernel hB ha (renewalPhysicalCantor_compact hρ.le (by linarith)).isClosed η n w).fst
      ≪(volume:Measure ℝ))(e:Fin k→Bool):
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    (fun t=>actualLiteralOldDensity hB ha hρ (by linarith) hC η w₀ ((w,t),e))=ᵐ[volume]
      (fun t=>actualLabelTimeDensity (actualLocationLabelKernel
        (actualLiteralStageKernel hB ha hC η n) (renewalPhysicalCantorLabel ρ d)) (w,t,e)):=by
  intro hC
  let κ:=actualLiteralStageKernel hB ha hC η n
  let W:=renewalInsertClock (Fin.last n) w w₀
  have hW:renewalForgetNewest W=w:=by
    funext j
    change renewalInsertClock (Fin.last n) w w₀ j.castSucc=w j
    rw [←Fin.succAbove_last_apply,renewalInsertClock_other]
  have hAC':(κ (renewalForgetNewest W)).fst≪(volume:Measure ℝ):=by rw [hW];exact hAC
  have h:=renewalLiteralInput_canonical_ae hρ hρ3 hd κ (actualLiteralStageKernel_support hB ha hC η n)
    (fun i=>renewalListScale B a i.val) W hAC' (actualLiteralStageKernel_closed hB ha hC η n W) e
  rw [hW] at h
  exact h

end Caloric.Actual
