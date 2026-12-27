import Caloric.ActualMatchedRenewalProjection

/-! Actual matched state invariance and complete one-step mass.
The common mark implies both next physical locations have the same
actual label. Therefore each subsequent matched attempt can reuse
the proven compact/member versus representative one-attempt bound. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

variable {E:Type*}[MeasurableSpace E][MeasurableEq E][MeasurableSpace.CountablyGenerated E]

def actualAttemptValidMark (C:Set (Spatial 1))(c:Spatial 1→E):Set ((ℝ×E)×Spatial 1):=
  {v|v.2∈C∧v.1.2=c v.2}
lemma actualAttemptValidMark_measurable {C:Set (Spatial 1)}(hC:IsClosed C){c:Spatial 1→E}(hc:Measurable c):
    MeasurableSet (actualAttemptValidMark C c):=
  (measurable_snd hC.measurableSet).inter (measurableSet_eq_fun measurable_fst.snd (hc.comp measurable_snd))

lemma actualAttemptLeft_support {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    {c:Spatial 1→E}(hc:Measurable c)(w:RenewalPhase)(s:MatchedRenewalState):
    ∀ᵐv∂actualMatchedAttemptLeft C hC c hc w s,v∈actualAttemptValidMark C c:=by
  unfold actualMatchedAttemptLeft
  rw [Kernel.map_apply _ (actualAttemptMarkedLocation_measurable hc),Kernel.comap_apply]
  change ∀ᵐv∂Measure.map (actualAttemptMarkedLocation c)
    (actualRenewalAttemptKernel C hC w (matchedRenewalLeft s)),v.2∈C∧v.1.2=c v.2
  rw [ae_map_iff (actualAttemptMarkedLocation_measurable hc).aemeasurable (actualAttemptValidMark_measurable hC hc)]
  exact (actualRenewalAttemptKernel_ae_C hC hCn w (matchedRenewalLeft s)).mono (fun v hv=>⟨hv,rfl⟩)

lemma actualAttemptRight_support {D:Set (Spatial 1)}(hD:IsClosed D)(hDn:D.Nonempty)
    {d:Spatial 1→E}(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState):
    ∀ᵐv∂actualMatchedAttemptRight D hD d hd w s,v∈actualAttemptValidMark D d:=by
  unfold actualMatchedAttemptRight
  rw [Kernel.map_apply _ (actualAttemptMarkedLocation_measurable hd),Kernel.comap_apply]
  change ∀ᵐv∂Measure.map (actualAttemptMarkedLocation d)
    (actualRenewalAttemptKernel D hD w (matchedRenewalRight s)),v.2∈D∧v.1.2=d v.2
  rw [ae_map_iff (actualAttemptMarkedLocation_measurable hd).aemeasurable (actualAttemptValidMark_measurable hD hd)]
  exact (actualRenewalAttemptKernel_ae_C hD hDn w (matchedRenewalRight s)).mono (fun v hv=>⟨hv,rfl⟩)

theorem actualMatchedAttempt_support {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hCn:C.Nonempty)(hDn:D.Nonempty){c d:Spatial 1→E}(hc:Measurable c)(hd:Measurable d)
    (w:RenewalPhase)(s:MatchedRenewalState):
    ∀ᵐv∂actualMatchedAttempt C D hC hD c d hc hd w s,
      v.2.1∈C∧v.2.2∈D∧c v.2.1=d v.2.2:=by
  let μ:=actualMatchedAttempt C D hC hD c d hc hd w s
  have hP:Measure.map matchedRecordLeft μ≤actualMatchedAttemptLeft C hC c hc w s:=
    actualMatchedLocationKernel_left (actualMatchedAttemptLeft C hC c hc w) (actualMatchedAttemptRight D hD d hd w) s
  have hQ:Measure.map matchedRecordRight μ≤actualMatchedAttemptRight D hD d hd w s:=
    actualMatchedLocationKernel_right (actualMatchedAttemptLeft C hC c hc w) (actualMatchedAttemptRight D hD d hd w) s
  have hL:∀ᵐv∂μ,v.2.1∈C∧v.1.2=c v.2.1:=by
    have h:=ae_mono hP (actualAttemptLeft_support hC hCn hc w s)
    change ∀ᵐv∂Measure.map matchedRecordLeft μ,v.2∈C∧v.1.2=c v.2 at h
    rw [ae_map_iff matchedRecordLeft_measurable.aemeasurable (actualAttemptValidMark_measurable hC hc)] at h
    exact h
  have hR:∀ᵐv∂μ,v.2.2∈D∧v.1.2=d v.2.2:=by
    have h:=ae_mono hQ (actualAttemptRight_support hD hDn hd w s)
    change ∀ᵐv∂Measure.map matchedRecordRight μ,v.2∈D∧v.1.2=d v.2 at h
    rw [ae_map_iff matchedRecordRight_measurable.aemeasurable (actualAttemptValidMark_measurable hD hd)] at h
    exact h
  filter_upwards [hL,hR] with v hl hr
  exact ⟨hl.1,hr.1,hl.2.symm.trans hr.2⟩

theorem actualMatchedRetry_support {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hCn:C.Nonempty)(hDn:D.Nonempty){c d:Spatial 1→E}(hc:Measurable c)(hd:Measurable d)
    (w:RenewalPhase)(s:MatchedRenewalState):
    ∀ᵐv∂actualMatchedRetry C D hC hD c d hc hd w s,v∈matchedRenewalValid C D c d w:=by
  by_cases hs:s∈matchedRenewalValid C D c d w
  · rw [actualMatchedRetry_at_valid hC hD hc hd w s hs]
    change ∀ᵐv∂Measure.map (matchedRecordState (E:=E))
      ((actualMatchedAttempt C D hC hD c d hc hd w s).restrict (matchedRecordOpen w)),
        v.2.1∈C∧v.2.2∈D∧c v.2.1=d v.2.2∧renewalActualOpenAt v.1 w
    rw [ae_map_iff matchedRecordState_measurable.aemeasurable (matchedRenewalValid_measurable hC hD hc hd w)]
    let μ:=actualMatchedAttempt C D hC hD c d hc hd w s
    have hM:∀ᵐv∂μ.restrict (matchedRecordOpen w),v.2.1∈C∧v.2.2∈D∧c v.2.1=d v.2.2:=
      ae_restrict_of_ae (actualMatchedAttempt_support hC hD hCn hDn hc hd w s)
    filter_upwards [hM,ae_restrict_mem (μ:=μ) (matchedRecordOpen_measurable w)] with v hv ho
    exact ⟨hv.1,hv.2.1,hv.2.2,ho⟩
  · rw [actualMatchedRetry_at_invalid hC hD hc hd w s hs];simp

lemma actualMatchedRetry_iterate_support {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hCn:C.Nonempty)(hDn:D.Nonempty){c d:Spatial 1→E}(hc:Measurable c)(hd:Measurable d)
    (w:RenewalPhase)(s:MatchedRenewalState)(hs:s∈matchedRenewalValid C D c d w)(n:ℕ):
    ∀ᵐv∂iterateSubkernel (actualMatchedRetry C D hC hD c d hc hd w) (Measure.dirac s) n,
      v∈matchedRenewalValid C D c d w:=by
  cases n with
  | zero=>rw [iterateSubkernel_zero];simpa [ae_dirac_eq] using hs
  | succ n=>
    rw [iterateSubkernel_succ,ae_iff]
    change ((iterateSubkernel (actualMatchedRetry C D hC hD c d hc hd w) (Measure.dirac s) n).bind
      (actualMatchedRetry C D hC hD c d hc hd w)) (matchedRenewalValid C D c d w)ᶜ=0
    rw [Measure.bind_apply (matchedRenewalValid_measurable hC hD hc hd w).compl (Kernel.measurable _).aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards with v
    exact ae_iff.mp (actualMatchedRetry_support hC hD hCn hDn hc hd w v)

lemma actualMatchedRetry_decay {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hCn:C.Nonempty)(hDn:D.Nonempty){c d:Spatial 1→E}(hc:Measurable c)(hd:Measurable d)
    (w:RenewalPhase)(s:MatchedRenewalState):
    actualMatchedRetry C D hC hD c d hc hd w s univ≤1/7:=by
  have h:=actual_matched_retry_left hC hD hCn hc hd w s univ
  rw [Measure.map_apply matchedRenewalLeft_measurable MeasurableSet.univ,preimage_univ] at h
  exact h.trans (renewalCompactReleaseKernel_mass_bound hC w _)

lemma actualMatched_attempt_total_mass {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hCn:C.Nonempty)(hDn:D.Nonempty){c d:Spatial 1→E}(hc:Measurable c)(hd:Measurable d)
    (w:RenewalPhase)(s:MatchedRenewalState):
    actualMatchedRetry C D hC hD c d hc hd w s univ+
        actualMatchedTerminal C D hC hD c d hc hd w s univ≤1:=by
  by_cases hs:s∈matchedRenewalValid C D c d w
  · rw [actualMatchedRetry_at_valid hC hD hc hd w s hs,actualMatchedTerminal_at_valid hC hD hc hd w s hs,
      Measure.map_apply matchedRecordState_measurable MeasurableSet.univ,
      Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,preimage_univ,
      ←Measure.add_apply,Measure.restrict_add_restrict_compl (matchedRecordOpen_measurable w)]
    have h:=actual_matched_full_left hC hD hc hd w s univ
    rw [Measure.map_apply (matchedRenewalLeft_measurable.comp matchedRecordState_measurable)
      MeasurableSet.univ,preimage_univ] at h
    exact h.trans_eq (show (actualRenewalAttemptKernel C hC w (matchedRenewalLeft s)) univ=1 from measure_univ)
  · rw [actualMatchedRetry_at_invalid hC hD hc hd w s hs,actualMatchedTerminal_at_invalid hC hD hc hd w s hs]
    simp

end Caloric.Actual
