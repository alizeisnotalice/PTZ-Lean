import Caloric.ActualMatchedRenewalSupport
import Caloric.ActualRenewalForeignTV

/-! True physical original one-clock whole output represented as the
actual terminal subkernel series on every open start. Comparing the
two actual output laws via the common positive marked trajectory
then uses only reference visit occupancy; all actual same-path
iterations have already been proved in the source restart law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

variable {E:Type*}[MeasurableSpace E][MeasurableEq E][MeasurableSpace.CountablyGenerated E]

/-- The original actual point-start first permitted hit is the true
mixture law with a Dirac entrance. -/
theorem actual_pointOutput_dirac {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState):
    renewalPointOutput C w s=renewalFullOutputMeasure C w (Measure.dirac s):=by
  let F (p:SpatialPath 1):RenewalReleaseSample:=(s,p)
  have hF:Measurable F:=measurable_const.prodMk measurable_id
  let G:=renewalAcceptedRecord C w
  have hG:Measurable G:=renewalAcceptedRecord_measurable hC w
  let A:=renewalFullFiniteRun C w
  have hA:MeasurableSet A:=renewalFullFiniteRun_measurable hC w
  unfold renewalPointOutput renewalFullOutputMeasure
  change Measure.map (G∘F) ((wienerMeasure 1).restrict (F⁻¹'A))=
    Measure.map G (((Measure.dirac s).prod (wienerMeasure 1)).restrict A)
  rw [Measure.dirac_prod,Measure.restrict_map hF hA,Measure.map_map hG hF]

theorem actual_open_pointOutput_series {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState)(hs:s∈renewalReleaseLive C w):
    renewalPointOutput C w s=
      Measure.sum (fun n:ℕ=>(iterateSubkernel (renewalCompactReleaseKernel C hC w) (Measure.dirac s) n).bind
        (renewalCompactTerminalKernel C hC w)):=by
  rw [actual_pointOutput_dirac hC w s,renewalFullOutputMeasure_series hC w _
    (by simpa [ae_dirac_eq] using hs.1)]
  have hZero:(Measure.dirac s).restrict (renewalClosedStarts w)=0:=by
    rw [Measure.restrict_eq_zero]
    rw [Measure.dirac_apply' _ (renewalClosedStarts_measurable w)]
    simp [renewalClosedStarts,hs.2]
  rw [hZero,zero_add]

theorem actual_open_markedOutput_series {C:Set (Spatial 1)}(hC:IsClosed C)
    {c:Spatial 1→E}(hc:Measurable c)(w:RenewalPhase)(s:RenewalReleaseState)(hs:s∈renewalReleaseLive C w):
    Measure.map (actualAttemptMark c) (renewalPointOutput C w s)=
      Measure.sum (fun n:ℕ=>(iterateSubkernel (renewalCompactReleaseKernel C hC w) (Measure.dirac s) n).bind
        (actualMarkedTerminalKernel C hC c hc w)):=by
  rw [actual_open_pointOutput_series hC w s hs,Measure.map_sum (actualAttemptMark_measurable hc).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_bind (Kernel.measurable _).aemeasurable (actualAttemptMark_measurable hc).aemeasurable]
  unfold actualMarkedTerminalKernel
  congr 1
  funext v
  exact (Kernel.map_apply _ (actualAttemptMark_measurable hc) v).symm

lemma actual_pointOutput_mass_le {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState):renewalPointOutput C w s univ≤1:=by
  have hF:Measurable (fun p:SpatialPath 1=>renewalAcceptedRecord C w (s,p)):=
    (renewalAcceptedRecord_measurable hC w).comp (measurable_const.prodMk measurable_id)
  unfold renewalPointOutput
  rw [Measure.map_apply hF
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  exact prob_le_one

/-- Genuine reference-visit charge for the actual two real marked
renewal laws. The input locations need only lie in their actual
carriers with identical true mark on the same open clock. The
uniform cost may depend on reference time; the theorem is used with
the source h^-1/2 cost after the actual one-attempt bound. -/
theorem actual_matched_physical_output_tv
    {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)(hCn:C.Nonempty)(hDn:D.Nonempty)
    {c d:Spatial 1→E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState)
    (hs:s∈matchedRenewalValid C D c d w)
    {cost:RenewalReleaseState→ℝ≥0∞}(hCost:Measurable cost)
    (hStep:∀v∈matchedRenewalValid C D c d w,
      signedMeasureTV (Measure.map (actualAttemptMark c) (actualRenewalAttemptKernel C hC w (matchedRenewalLeft v)))
        (Measure.map (actualAttemptMark d) (actualRenewalAttemptKernel D hD w (matchedRenewalRight v)))≤cost (matchedRenewalLeft v)):
    signedMeasureTV (Measure.map (actualAttemptMark c) (renewalPointOutput C w (matchedRenewalLeft s)))
      (Measure.map (actualAttemptMark d) (renewalPointOutput D w (matchedRenewalRight s)))≤
       2*(∑'n:ℕ,∫⁻v,cost v∂iterateSubkernel (renewalCompactReleaseKernel C hC w) (Measure.dirac (matchedRenewalLeft s)) n):=by
  let μ:=Measure.dirac s
  let ν:=Measure.dirac (matchedRenewalLeft s)
  let ν':=Measure.dirac (matchedRenewalRight s)
  let K:=actualMatchedRetry C D hC hD c d hc hd w
  let T:=actualMatchedTerminal C D hC hD c d hc hd w
  let R:=renewalCompactReleaseKernel C hC w
  let U:=actualMarkedTerminalKernel C hC c hc w
  let R':=renewalCompactReleaseKernel D hD w
  let U':=actualMarkedTerminalKernel D hD d hd w
  have hS:matchedRenewalLeft s∈renewalReleaseLive C w:=⟨hs.1,hs.2.2.2⟩
  have hS':matchedRenewalRight s∈renewalReleaseLive D w:=⟨hs.2.1,hs.2.2.2⟩
  have hO:=actual_open_markedOutput_series hC hc w (matchedRenewalLeft s) hS
  have hO':=actual_open_markedOutput_series hD hd w (matchedRenewalRight s) hS'
  have hMass:(Measure.sum (fun n:ℕ=>(iterateSubkernel R ν n).bind U)) univ≤1:=by
    change (Measure.sum (fun n:ℕ=>(iterateSubkernel R ν n).bind U)) univ≤_
    rw [←hO,Measure.map_apply (actualAttemptMark_measurable hc) MeasurableSet.univ,preimage_univ]
    exact actual_pointOutput_mass_le hC w _
  have hMass':(Measure.sum (fun n:ℕ=>(iterateSubkernel R' ν' n).bind U')) univ≤1:=by
    rw [←hO',Measure.map_apply (actualAttemptMark_measurable hd) MeasurableSet.univ,preimage_univ]
    exact actual_pointOutput_mass_le hD w _
  have hLoss:∀n:ℕ,∀ᵐv∂iterateSubkernel K μ n,matchedReleaseLoss K T v≤cost (matchedRenewalLeft v):=by
    intro n
    filter_upwards [actualMatchedRetry_iterate_support hC hD hCn hDn hc hd w s hs n] with v hv
    have hEq:=actual_matched_attempt_mass_loss hC hD hc hd w v hv
    change 2*matchedReleaseLoss K T v=_ at hEq
    calc
      _≤2*matchedReleaseLoss K T v:=by rw [two_mul];exact le_add_left le_rfl
      _≤_:=hEq.le.trans (hStep v hv)
  have hM:Measure.map matchedRenewalLeft μ≤ν:=by unfold μ ν;rw [Measure.map_dirac' matchedRenewalLeft_measurable]
  have hM':Measure.map matchedRenewalRight μ≤ν':=by unfold μ ν';rw [Measure.map_dirac' matchedRenewalRight_measurable]
  letI:IsFiniteMeasure (Measure.sum (fun n:ℕ=>(iterateSubkernel R ν n).bind U)):=⟨lt_of_le_of_lt hMass ENNReal.one_lt_top⟩
  letI:IsFiniteMeasure (Measure.sum (fun n:ℕ=>(iterateSubkernel R' ν' n).bind U')):=⟨lt_of_le_of_lt hMass' ENNReal.one_lt_top⟩
  change signedMeasureTV
    (Measure.map (actualAttemptMark c) (renewalPointOutput C w (matchedRenewalLeft s)))
    (Measure.map (actualAttemptMark d) (renewalPointOutput D w (matchedRenewalRight s)))≤
       2*(∑'n:ℕ,∫⁻v,cost v∂iterateSubkernel R ν n)
  have h1:Measure.map (actualAttemptMark c) (renewalPointOutput C w (matchedRenewalLeft s))=
    Measure.sum (fun n:ℕ=>(iterateSubkernel R ν n).bind U):=hO
  have h2:Measure.map (actualAttemptMark d) (renewalPointOutput D w (matchedRenewalRight s))=
    Measure.sum (fun n:ℕ=>(iterateSubkernel R' ν' n).bind U'):=hO'
  rw [signedMeasureTV_congr h1 h2]
  exact actual_matched_regenerative_tv matchedRenewalLeft matchedRenewalLeft_measurable matchedRenewalRight
    matchedRenewalRight_measurable K T R U R' U' μ ν ν'
    (actual_matched_retry_left hC hD hCn hc hd w) (actual_matched_terminal_left hC hD hCn hc hd w)
    (actual_matched_retry_right hC hD hDn hc hd w) (actual_matched_terminal_right hC hD hDn hc hd w)
    hM hM' (actualMatched_attempt_total_mass hC hD hCn hDn hc hd w)
    (actualMatchedRetry_decay hC hD hCn hDn hc hd w) hMass hMass' hCost hLoss

end Caloric.Actual
