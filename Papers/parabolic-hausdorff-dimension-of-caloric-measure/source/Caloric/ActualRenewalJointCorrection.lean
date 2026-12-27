import Caloric.ActualRenewalOpenCorrection

/-! Actual positive joint measure for the old-list correction,
retaining the true input label/old clocks/time as well as output.
Initial old-closed and newest-open gates are unweighted geometric
carriers. All adapted powers weight the same joint measure.
Domination holds at the joint measure level, so source Lemma7's
positive-subkernel strong estimate genuinely applies to it.
No absolutely-continuous product-kernel assumption is made.
Source-only until kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

variable {X Y V:Type*}[MeasurableSpace X][MeasurableSpace Y][MeasurableSpace V]

/-- Weight after a joint pushforward, or equivalently weight the
actual original samples by their input record and map the output.
This is valid even for singular joint laws. -/
theorem actual_joint_transport_weighted_marginal (μ:Measure V)
    (F:V→Y)(J:V→X)(hF:Measurable F)(hJ:Measurable J)
    (f:X→ℝ≥0∞)(hf:Measurable f):
    Measure.map Prod.fst ((Measure.map (fun v=>(F v,J v)) μ).withDensity (f∘Prod.snd))=
      Measure.map F (μ.withDensity (f∘J)):=by
  have hG:Measurable (fun v=>(F v,J v)):=hF.prodMk hJ
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg measurable_fst,lintegral_map hg hF]
  change (∫⁻z,(g∘Prod.fst) z∂(Measure.map (fun v=>(F v,J v)) μ).withDensity (f∘Prod.snd))=
    (∫⁻v,(g∘F) v∂μ.withDensity (f∘J))
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp measurable_snd) (hg.comp measurable_fst),
    lintegral_withDensity_eq_lintegral_mul _ (hf.comp hJ) (hg.comp hF)]
  let W:Y×X→ℝ≥0∞:=fun z=>f z.2*g z.1
  have hW:Measurable W:=(hf.comp measurable_snd).mul (hg.comp measurable_fst)
  change (∫⁻z,W z∂Measure.map (fun v=>(F v,J v)) μ)=_
  rw [lintegral_map hW hG]
  rfl

def renewalExperimentOldClosed {n:ℕ}(B:ℕ)(a:ℝ≥0):Set (RenewalExperiment n):=
  {v|renewalOlderAllClosed (fun j=>renewalListScale B a j.val) (renewalExperimentParam v)}

theorem renewalExperimentOldClosed_measurable {n:ℕ}(B:ℕ)(a:ℝ≥0):
    MeasurableSet (renewalExperimentOldClosed (n:=n) B a):=by
  change MeasurableSet (renewalExperimentParam ⁻¹'
    {v:RenewalIncomingParam n|renewalOlderAllClosed (fun j=>renewalListScale B a j.val) v})
  exact (renewalExperimentParam_measurable n) (renewalOlderAllClosed_measurable _)

def renewalActualJointCorrectionGate {n B:ℕ}(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(i:Fin (n+1)):
    Set (RenewalExperiment n):=
  renewalFinalListFinite (B:=B) a κ C x₀ i∩
    (renewalExperimentOldClosed B a∩renewalExperimentLiveTail B a κ C x₀ i.val)

theorem renewalActualJointCorrectionGate_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1)):
    MeasurableSet (renewalActualJointCorrectionGate (B:=B) a κ C x₀ i):=
  (renewalFinalListFinite_measurable hB ha κ hC x₀ i).inter
    ((renewalExperimentOldClosed_measurable B a).inter
      (renewalExperimentLiveTail_measurable hB ha κ hC x₀ i.val))

/-- An older-closed weighted finite final correction is supported
on the true joint gate; equality, not only total-mass control. -/
theorem renewalActualJointCorrectionGate_weight {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<Fin.last n):
    ((renewalExperimentLaw n).restrict (renewalActualJointCorrectionGate (B:=B) a κ C x₀ i)).withDensity
        (fun v=>f (renewalExperimentParam v))=
      (renewalWeightedExperiment f).restrict (renewalFinalListFinite (B:=B) a κ C x₀ i):=by
  let A:=renewalFinalListFinite (B:=B) a κ C x₀ i
  let U:=renewalActualJointCorrectionGate (B:=B) a κ C x₀ i
  let ν:=renewalExperimentLaw n
  have hA:=renewalFinalListFinite_measurable hB ha κ hC x₀ i
  have hU:=renewalActualJointCorrectionGate_measurable hB ha κ hC x₀ i
  have he:=renewalFinalList_open_weight hB ha κ hC hx₀ f hOlder i hi
  change (ν.restrict U).withDensity (fun v=>f (renewalExperimentParam v))=
    (ν.withDensity (fun v=>f (renewalExperimentParam v))).restrict A
  rw [←restrict_withDensity hU]
  ext E hE
  rw [Measure.restrict_apply hE,Measure.restrict_apply hE,
    withDensity_apply _ (hE.inter hU),withDensity_apply _ (hE.inter hA),
    ←lintegral_indicator (hE.inter hU),←lintegral_indicator (hE.inter hA)]
  apply lintegral_congr_ae
  filter_upwards [he] with v hv
  by_cases h:v∈E∩A
  · rw [indicator_of_mem h]
    by_cases hG:v∈E∩U
    · rw [indicator_of_mem hG]
    · rw [indicator_of_notMem hG]
      have hClo:renewalOlderAllClosed (fun j=>renewalListScale B a j.val)
          (renewalExperimentParam v)→
          renewalActualOpenAt (v.2.1/renewalListScale B a n) (v.1 (Fin.last n))→False:=
        fun hOld hOpen=>hG ⟨h.1,h.2,hOld,hOpen,h.2.2⟩
      by_cases hOld:renewalOlderAllClosed (fun j=>renewalListScale B a j.val)
          (renewalExperimentParam v)
      · have hNot:=hClo hOld
        rw [indicator_of_mem h.2,indicator_of_mem h.2] at hv
        change f (v.1,v.2.1)=renewalNewestOpenInput (B:=B) a f (v.1,v.2.1) at hv
        rw [renewalNewestOpenInput_zero_if_closed a f _ _ hNot] at hv
        exact hv.symm
      · classical
        have hx:∃j:Fin (n+1),j.val<n∧renewalActualOpenAt
            (v.2.1/renewalListScale B a j.val) (v.1 j):=by
          unfold renewalOlderAllClosed at hOld
          push_neg at hOld
          obtain ⟨j,hj⟩:=hOld
          exact ⟨j.castSucc,j.isLt,hj⟩
        obtain ⟨j,hj,hOpen⟩:=hx
        exact (hOlder _ _ j hj hOpen).symm
  · have hN:v∉E∩U:=fun hU=>h ⟨hU.1,hU.2.1⟩
    rw [indicator_of_notMem hN,indicator_of_notMem h]

/-- Positive correction transport in output-input order, for an
arbitrary measurable input record and arbitrary measurable output
label/time/clock record. -/
def renewalActualJointCorrection {n B:ℕ}(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(i:Fin (n+1))
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X):
    Measure (Y×X):=
  Measure.map (fun v=>(L (renewalExperimentRecord B a κ C x₀ 0 v),J (renewalExperimentParam v)))
    ((renewalExperimentLaw n).restrict (renewalActualJointCorrectionGate (B:=B) a κ C x₀ i))

def renewalActualJointLiveTail {n B:ℕ}(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(m:ℕ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X):
    Measure (Y×X):=
  Measure.map (fun v=>(L (renewalExperimentRecord B a κ C x₀ m v),J (renewalExperimentParam v)))
    ((renewalExperimentLaw n).restrict (renewalExperimentLiveTail B a κ C x₀ m))

/-- True measure comparison retaining input and output jointly.
In particular this gives the precise domination premise for the
source Lemma7 positive-joint-subkernel Schur receiver. -/
theorem renewalActualJointCorrection_le_live {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1))
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X)
    (hL:Measurable L)(hJ:Measurable J):
    renewalActualJointCorrection (B:=B) a κ C x₀ i L J≤
      renewalActualJointLiveTail (B:=B) a κ C x₀ i.val L J:=by
  let U:=renewalActualJointCorrectionGate (B:=B) a κ C x₀ i
  let V:=renewalExperimentLiveTail B a κ C x₀ i.val
  let F:RenewalExperiment n→Y×X:=fun v=>(L (renewalExperimentRecord B a κ C x₀ 0 v),J (renewalExperimentParam v))
  let G:RenewalExperiment n→Y×X:=fun v=>(L (renewalExperimentRecord B a κ C x₀ i.val v),J (renewalExperimentParam v))
  have hU:=renewalActualJointCorrectionGate_measurable hB ha κ hC x₀ i
  have hG:Measurable G:=(hL.comp (renewalExperimentRecord_measurable hB ha κ hC x₀ i.val)).prodMk
    (hJ.comp (renewalExperimentParam_measurable n))
  have hEq:F=ᵐ[(renewalExperimentLaw n).restrict U]G:=
    (ae_restrict_mem hU).mono (fun v hv=>by
      dsimp [F,G]
      rw [renewalFinalList_record_eq hB ha κ hC x₀ i v hv.1.1 hv.1.2])
  change Measure.map F ((renewalExperimentLaw n).restrict U)≤Measure.map G ((renewalExperimentLaw n).restrict V)
  rw [Measure.map_congr hEq]
  have hSub:U⊆V:=fun v hv=>hv.2.2
  exact Measure.map_mono (Measure.restrict_mono hSub le_rfl) hG

/-- The fixed positive joint correction weighted by ANY input
function supported on actual older-closed starts is the
actual terminal correction submeasure projected to the desired
output. This is the exact common operator of all adapted powers. -/
theorem renewalActualJointCorrection_weighted {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (i:Fin (n+1))(hi:i<Fin.last n)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X)
    (hL:Measurable L)(hJ:Measurable J)(f:X→ℝ≥0∞)(hf:Measurable f)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (J (w,t))=0):
    Measure.map Prod.fst ((renewalActualJointCorrection (B:=B) a κ C x₀ i L J).withDensity (f∘Prod.snd))=
      Measure.map L (renewalActualFinalSubmeasure (B:=B) a κ C x₀ i (f∘J)):=by
  let U:=renewalActualJointCorrectionGate (B:=B) a κ C x₀ i
  let F:=renewalExperimentRecord B a κ C x₀ 0
  let V:RenewalExperiment n→RenewalIncomingParam n:=renewalExperimentParam
  have hF:=renewalExperimentRecord_measurable hB ha κ hC x₀ 0
  have hV:=renewalExperimentParam_measurable n
  calc
    _ = Measure.map (L∘F) (((renewalExperimentLaw n).restrict U).withDensity (f∘(J∘V))):=
      actual_joint_transport_weighted_marginal ((renewalExperimentLaw n).restrict U)
        (L∘F) (J∘V) (hL.comp hF) (hJ.comp hV) f hf
    _ = _ := by
      change Measure.map (L∘F) (((renewalExperimentLaw n).restrict
        (renewalActualJointCorrectionGate (B:=B) a κ C x₀ i)).withDensity
          (fun v=>(f∘J) (renewalExperimentParam v)))=_
      rw [renewalActualJointCorrectionGate_weight hB ha κ hC hx₀ (f∘J) hOlder i hi,
        ←Measure.map_map hL hF]
      rfl

end Caloric.Actual
