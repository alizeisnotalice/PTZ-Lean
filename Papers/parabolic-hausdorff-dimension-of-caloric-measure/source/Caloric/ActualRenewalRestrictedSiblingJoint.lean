import Caloric.ActualRenewalRestrictedSiblingReference

/-! Exact isolated open joint as an external older-clock/parent
integral of the actual normalized single-clock restricted L7
joint. This proves the complete physical test identity on the
SAME joint used by TV and by the full L6 comparison. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

theorem actualRestrictedSibling_joint_test {n k B:ℕ}(hB:0<B){d:ℝ≥0}(hd:0<d)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (H:RenewalComparisonJointType n k→ℝ≥0∞)(hH:Measurable H)
    (z:RenewalSiblingFamily n k):
    let G:=renewalRestrictedSibling hρ (by linarith:ρ<1) z.2
    (∫⁻v,H (renewalRestrictedSiblingOut d z v.1,renewalRestrictedSiblingIn d z v.2)
        ∂actualRestrictedListJointTransport G B (renewalRestrictedSiblingLocation ρ z.2))=
      ∫⁻v,∫⁻w,renewalIsolatedOpenTest d ρ H
        (((z.1,(d:ℝ)*v.1),actualCantorChild z.2 v.2),w)∂renewalClockMeasure
          ∂(volume:Measure ℝ).prod (Measure.count:Measure Bool):=by
  intro G
  let J:RestrictedListOutput 0 Bool×RestrictedListInput 0 Bool→ℝ≥0∞:=fun v=>
    H (renewalRestrictedSiblingOut d z v.1,renewalRestrictedSiblingIn d z v.2)
  have hJ:Measurable J:=hH.comp
    (((renewalRestrictedSiblingOut_measurable d).comp (measurable_const.prodMk measurable_fst)).prodMk
      ((renewalRestrictedSiblingIn_measurable d).comp (measurable_const.prodMk measurable_snd)))
  change (∫⁻v,J v∂_)=_
  rw [actualRestrictedListJointTransport_integral G B hρ hρ3 _ hJ]
  let X:RestrictedListInput 0 Bool→Spatial 1:=fun v=>actualNormalizedCantorRep ρ (actualCantorChild z.2 v.2.2)
  have hX:Measurable X:=(measurable_of_countable (fun b:Bool=>actualNormalizedCantorRep ρ (actualCantorChild z.2 b))).comp measurable_snd.snd
  have hLoc:∀i,renewalRestrictedSiblingLocation ρ z.2 i=Measure.dirac (X i):=by
    intro i
    rw [renewalRestrictedSiblingLocation,Kernel.deterministic_apply]
  simp_rw [hLoc,lintegral_dirac]
  let L:RestrictedListInput 0 Bool×(RenewalPhase×SpatialPath 1)→ℝ≥0∞:=fun v=>
    if (((v.1,v.2.1),X v.1),v.2.2)∈restrictedSampleLive G B then
      J (restrictedSampleOutput G B (((v.1,v.2.1),X v.1),v.2.2),v.1) else 0
  let R:RestrictedListInput 0 Bool×(RenewalPhase×SpatialPath 1)→RestrictedListSample 0 Bool:=
    fun v=>(((v.1,v.2.1),X v.1),v.2.2)
  have hR:Measurable R:=((measurable_fst.prodMk measurable_snd.fst).prodMk (hX.comp measurable_fst)).prodMk measurable_snd.snd
  have hL:Measurable L:=Measurable.ite (hR (restrictedSampleLive_measurable G B))
    (hJ.comp (((restrictedSampleOutput_measurable G B hρ hρ3).comp hR).prodMk measurable_fst)) measurable_const
  let T:RestrictedListInput 0 Bool→ℝ≥0∞:=fun i=>∫⁻w,∫⁻p,L (i,w,p)∂wienerMeasure 1∂renewalClockMeasure
  have hT:=actual_nested_measurable renewalClockMeasure (wienerMeasure 1) L hL
  change (∫⁻i,T i∂restrictedListInputReference 0 Bool)=_
  rw [actual_restricted_zero_input_reference T hT]
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro w
  exact (renewalIsolatedOpenTest_restricted_point hB hd hρ hρ3 H hH z v.1 v.2 w).symm

theorem renewalIsolatedOpenJoint_normalized_integral {n k B:ℕ}(hB:0<B){d:ℝ≥0}(hd:0<d)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (H:RenewalComparisonJointType n k→ℝ≥0∞)(hH:Measurable H):
    let S(z:RenewalSiblingFamily n k):=
      actualRestrictedListJointTransport (renewalRestrictedSibling hρ (by linarith:ρ<1) z.2) B
        (renewalRestrictedSiblingLocation ρ z.2)
    (∫⁻v,H v∂renewalComparisonIsolatedOpenJoint d ρ K hC x₀ w₀)=
      (d:ℝ≥0∞)*∫⁻z,∫⁻v,H (renewalRestrictedSiblingOut d z v.1,renewalRestrictedSiblingIn d z v.2)
        ∂S z∂renewalSiblingFamilyMeasure n k:=by
  intro S
  rw [renewalIsolatedOpenJoint_block_test hd hρ hρ3 K hC x₀ w₀ H hH]
  congr 1
  apply lintegral_congr
  intro z
  exact (actualRestrictedSibling_joint_test hB hd hρ hρ3 H hH z).symm

end Caloric.Actual
