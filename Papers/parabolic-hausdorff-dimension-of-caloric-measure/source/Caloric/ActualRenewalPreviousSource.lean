import Caloric.ActualRenewalGroupedHit
import Caloric.ActualRenewalCorrectionKernel

/-! Application-specific actual previous physical hit input. Every
old clock in the genuine finite previous list is closed at the
actual hit. A group-restricted location distribution is selected
causally by the actual left RN ratio/Stieltjes kernel, then extended
independently of the new clock. All density hypotheses of literal
Lemma9 (including zero-preserving measurable powers) follow, and
the original joint hit law is restored for each clock realization
where its time marginal is absolutely continuous. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

theorem renewalPreviousPhysical_inputs {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(z:SpaceTime 1)
    (L:Spatial 1→ℝ)(hL:Measurable L){G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ):
    let r:Fin (n+2)→ℝ:=fun i=>renewalListScale B a i.val
    let hr:∀i,0<r i:=fun i=>renewalListScale_pos hB ha i.val
    let κ:=renewalTailPhysicalGroupedHitKernel (n:=n) hB ha hC 0 z L hG
    let f:=renewalOlderInputDensity r κ
    let K:=renewalOlderLocationKernel κ G x₀
    Measurable f∧renewalInputDensityAdapted r hr f∧renewalNewestIndependent f∧
    (∀w t (i:Fin (n+2)),i.val < n+1 → renewalActualOpenAt (t/r i) (w i) → f (w,t)=0)∧
    IsMarkovKernel K∧renewalInputLawAdapted r hr K∧
      renewalNewestIndependent (fun v=>K v):=by
  intro r hr κ f K
  have hCDF:=renewalTailPhysicalGroupedHitKernel_CDF_past (n:=n) hB ha hC 0 z L hL hG
  exact ⟨renewalOlderInputDensity_measurable r κ,
    renewalOlderInputDensity_adapted r hr κ hCDF.1,
    renewalOlderInputDensity_independent r κ,
    renewalOlderInputDensity_closed r κ,
    renewalOlderLocationKernel_markov κ G hG x₀,
    renewalOlderLocationKernel_adapted r hr κ hG x₀ hCDF.1 hCDF.2,
    renewalOlderLocationKernel_independent κ G x₀⟩

/-- Actual previous-hit grouped joint law restored by exactly the
newest-independent adapted incoming density and conditional
sampling. AC of the original (unrestricted) actual previous time
marginal suffices; restriction to the group can only decrease it. -/
theorem renewalPreviousPhysical_joint_law {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(z:SpaceTime 1)
    (L:Spatial 1→ℝ)(hL:Measurable L){G:Set ℝ}(hG:MeasurableSet G){x₀:ℝ}(hx₀:x₀∈G)
    (w:RenewalFamily (n+2))
    (hAC:(renewalTailPhysicalHitKernel hB ha hC 0 z L (renewalForgetNewest w)).fst≪(volume:Measure ℝ)):
    let r:Fin (n+2)→ℝ:=fun i=>renewalListScale B a i.val
    let κ:=renewalTailPhysicalGroupedHitKernel (n:=n) hB ha hC 0 z L hG
    let f:=renewalOlderInputDensity r κ
    let K:=renewalOlderLocationKernel κ G x₀
    letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
    Measure.map (fun v:ℝ×ℝ=>(v.1,renewalKernelGroupQuantile K G x₀ ((w,v.1),v.2)))
      ((volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform)=κ (renewalForgetNewest w):=by
  intro r κ f K
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  let g:=renewalForgetNewest w
  have hν:(κ g).fst≪(volume:Measure ℝ):=
    (Measure.absolutelyContinuous_of_le
      (renewalTailPhysicalGroupedHitKernel_time_le hB ha hC 0 z L hG g)).trans hAC
  have hSupp:∀ᵐt∂(κ g).fst,renewalOlderAllClosed r (w,t):=by
    filter_upwards [renewalTailPhysicalGroupedHitKernel_closed_support hB ha hC 0 z L hL hG g] with t ht
    intro j
    exact ht j (Nat.zero_le j.val)
  exact renewalOlderInput_joint_law r κ w hν hSupp hG hx₀
    (renewalTailPhysicalGroupedHitKernel_group_support hB ha hC 0 z L hG g)

/-- Exact actual L1 correction operator for the causal previous
physical hit and *every* positive Borel zero-preserving density
transform. In particular the two powers in the manuscript's
interpolation step use the same actual conditional law and same
fixed positive correction kernel. -/
theorem renewalPreviousPhysical_correction_L1 {n M:ℕ}(hM:16 ≤ M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(z:SpaceTime 1)
    (L:Spatial 1→ℝ)(hL:Measurable L){G:Set ℝ}(hG:MeasurableSet G)
    {x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)(w₀:RenewalPhase)
    (F:ℝ≥0∞→ℝ≥0∞)(hF:Measurable F)(hF0:F 0=0)
    (i:Fin (n+2))(hi:i < Fin.last (n+1)):
    let r:Fin (n+2)→ℝ:=fun j=>renewalListScale (2*M) a j.val
    let κ:=renewalTailPhysicalGroupedHitKernel (n:=n) (by omega:0<2*M) ha hC.isClosed 0 z L hG
    let f:=F∘renewalOlderInputDensity r κ
    let K:=renewalOlderLocationKernel κ G x₀
    letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
    (((renewalParameterLaw (n+1)).withDensity f).bind
      (renewalActualFinalKernel (by omega:0<2*M) ha K hC.isClosed x₀ i)) univ≤
      ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*√(((2*M:ℕ):ℝ)⁻¹))^(n+1-i.val))*
        ((renewalParameterLaw (n+1)).withDensity f) univ:=by
  intro r κ f K
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  obtain ⟨hf0,hfPast,hfInd,hfClosed,hK,hKPast,hKInd⟩:=
    renewalPreviousPhysical_inputs (n:=n) (by omega:0<2*M) ha hC.isClosed z L hL hG x₀
  obtain ⟨hf,hfp,hfi,hfc⟩:=renewalInput_transform r
    (fun j=>renewalListScale_pos (by omega:0<2*M) ha j.val)
    (renewalOlderInputDensity r κ) hf0 hfPast hfInd hfClosed F hF hF0
  exact renewalActualFinalKernel_L1 hM ha K hKPast hKInd hC hCn hx₀ w₀
    f hf hfp hfi hfc i hi

end Caloric.Actual
