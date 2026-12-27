import Caloric.ActualWindowTransfer

/-! Literal physical retry transport sends a window-density input
to exactly the manuscript labelled return density. The source
integral recurrence is now a consequence of the actual continuous
Wiener release subkernel, not a replacement model. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

def pairRetryKernel (w:RenewalPhase) : Kernel RenewalReleaseState RenewalReleaseState :=
  renewalCompactReleaseKernel physicalPair physicalPair_closed w

instance (w:RenewalPhase):IsFiniteKernel (pairRetryKernel w):=by
  unfold pairRetryKernel
  infer_instance

lemma pairRetryKernel_integral (w:RenewalPhase) (i:WindowIndex) {h:ℝ}
    (hh:h∈Ioo (0:ℝ) 1) {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairRetryKernel w (pairOpenState w i.1 i.2 h))=
      ∑'j:WindowIndex,∫⁻t,pairWindowKernel w i j h t*g (pairOpenState w j.1 j.2 t)∂unitResidualVolume := by
  unfold pairRetryKernel
  have he:=actual_pair_attempt_transport true w i.1 i.2 hh
  simp only [if_pos rfl,if_true] at he
  rw [he,lintegral_add_measure,
    actual_pair_openAttempt_integral w i.1 i.2 false h hg,
    actual_pair_openAttempt_integral w i.1 i.2 true h hg,
    ENNReal.tsum_prod']
  simp only [tsum_fintype,Fintype.sum_bool,pairWindowKernel]
  rw [←ENNReal.tsum_add]
  apply tsum_congr
  intro j
  exact add_comm _ _

lemma pair_label_return_reindexed (A:Bool→ℤ→ℝ→ℝ≥0∞) (w:RenewalPhase)
    (hA:∀i j,Measurable (A i j)) (j:WindowIndex) {t:ℝ} (ht:0<t) :
    (∑'i:WindowIndex,∫⁻h,pairWindowKernel w i j h t*A i.2 i.1 h∂unitResidualVolume)=
      pairLabelReturn A w.1 j.2 j.1 t := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,Fintype.sum_bool]
  have hOld (i:ℤ) (hi:j.1≤ i) (side:Bool) :
      (∫⁻h,pairWindowKernel w (i,side) j h t*A side i h∂unitResidualVolume)=0 := by
    simp_rw [pairWindowKernel_old_zero w (i,side) j hi _ ht,zero_mul,lintegral_zero]
  rw [earlierWindow_tsum j.1 (h0:=fun i hi=>by simp only [hOld i hi true,hOld i hi false,add_zero])]
  unfold pairLabelReturn
  apply tsum_congr
  intro k
  let i:=j.1-((k+1:ℕ):ℤ)
  let r:=pairEarlierAge w.1 j.1 k t
  have h0:Measurable (fun h=>pairLabelAttempt j.2 false h r*A false i h) :=
    ((pairLabelAttempt_measurable j.2 false).comp (measurable_id.prodMk measurable_const)).mul (hA false _)
  have h1:Measurable (fun h=>pairLabelAttempt j.2 true h r*A true i h) :=
    ((pairLabelAttempt_measurable j.2 true).comp (measurable_id.prodMk measurable_const)).mul (hA true _)
  change (∫⁻h,pairLabelAttempt j.2 true h r*A true i h∂unitResidualVolume)+
      (∫⁻h,pairLabelAttempt j.2 false h r*A false i h∂unitResidualVolume)=_
  rw [add_comm,←lintegral_add_left h0]
  rfl

lemma pairLabelReturn_fixed_measurable (A:Bool→ℤ→ℝ→ℝ≥0∞) (w:RenewalPhase)
    (hA:∀i j,Measurable (A i j)) (side:Bool) (j:ℤ) :
    Measurable (pairLabelReturn A w.1 side j) := by
  unfold pairLabelReturn
  apply Measurable.tsum
  intro k
  let G (p:ℝ×ℝ):= (p.2,pairEarlierAge w.1 j k p.1)
  have hG:Measurable G:=measurable_snd.prodMk (measurable_const.sub measurable_fst)
  exact ((((pairLabelAttempt_measurable side false).comp hG).mul
    ((hA false _).comp measurable_snd)).add
      (((pairLabelAttempt_measurable side true).comp hG).mul
        ((hA true _).comp measurable_snd))).lintegral_prod_right'

/-- Exact physical weighted-density propagation, valid for arbitrary
measurable nonnegative release densities and infinitely many windows. -/
theorem actual_pair_release_flow (w:RenewalPhase) (A:Bool→ℤ→ℝ→ℝ≥0∞)
    (hA:∀i j,Measurable (A i j)) :
    (pairReleaseWeightMeasure w A).bind (pairRetryKernel w)=
      pairReleaseWeightMeasure w (fun i j h=>pairLabelReturn A w.1 i j h) := by
  apply Measure.ext_of_lintegral
  intro g hg
  let Q (s:RenewalReleaseState):=∫⁻t,g t∂pairRetryKernel w s
  have hQ:Measurable Q := (hg.comp measurable_snd).lintegral_kernel_prod_right'
  rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable hg.aemeasurable]
  change (∫⁻s,Q s∂pairReleaseWeightMeasure w A)=_
  rw [pairReleaseWeightMeasure_integral w A hA hQ,
    pairReleaseWeightMeasure_integral w _ (pairLabelReturn_fixed_measurable A w hA) hg]
  let G (j:WindowIndex) (t:ℝ) := g (pairOpenState w j.1 j.2 t)
  have hG (j:WindowIndex):Measurable (G j):=hg.comp (pairOpenState_measurable _ _ _)
  have hTon := actual_window_Tonelli (fun i:WindowIndex=>A i.2 i.1)
    (pairWindowKernel w) G (fun i=>hA i.2 i.1) (pairWindowKernel_measurable w) hG
  have hLeft (i:WindowIndex) :
      (∫⁻h,A i.2 i.1 h*Q (pairOpenState w i.1 i.2 h)∂unitResidualVolume)=
        ∫⁻h,A i.2 i.1 h*(∑'j:WindowIndex,∫⁻t,pairWindowKernel w i j h t*G j t∂unitResidualVolume)∂unitResidualVolume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with h hh
    rw [show Q (pairOpenState w i.1 i.2 h)=_ from pairRetryKernel_integral w i hh hg]
  simp_rw [hLeft]
  rw [hTon]
  apply tsum_congr
  intro j
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  change _=pairLabelReturn A w.1 j.2 j.1 t*G j t
  rw [pair_label_return_reindexed A w hA j ht.1,mul_comm]

end Caloric.Actual
