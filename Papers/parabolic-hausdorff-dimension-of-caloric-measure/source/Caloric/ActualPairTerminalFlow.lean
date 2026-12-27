import Caloric.ActualPairClosedGate

/-! Literal physical terminal transport: the actual accepted first
attempt in a closed phase, as a genuine density in the receiving
closure age. All past release windows counted once, including the
current window. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def closedResidualVolume (w:RenewalPhase) (j:WindowIndex) : Measure ℝ :=
  volume.restrict (actualPairClosedAge w.1 j.1)
instance closedResidualVolume_finite (w:RenewalPhase) (j:WindowIndex) :
    IsFiniteMeasure (closedResidualVolume w j) := ⟨by
  unfold closedResidualVolume actualPairClosedAge
  rw [Measure.restrict_apply_univ,Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top⟩

def pairTerminalKernel (w:RenewalPhase) : Kernel RenewalReleaseState RenewalReleaseState :=
  renewalCompactTerminalKernel physicalPair physicalPair_closed w

instance (w:RenewalPhase):IsFiniteKernel (pairTerminalKernel w):=by
  unfold pairTerminalKernel
  infer_instance

def pairClosedWindowKernel (w:RenewalPhase) (i j:WindowIndex) (h r:ℝ) : ℝ≥0∞ :=
  pairLabelAttempt j.2 i.2 h (actualPairReceivedAge w.1 i.1 j.1 r)

lemma pairClosedWindowKernel_measurable (w:RenewalPhase) (i j:WindowIndex) :
    Measurable (uncurry (pairClosedWindowKernel w i j)) := by
  let G := fun p:ℝ×ℝ=>pairLabelAttempt j.2 i.2 p.1 p.2
  have hG:Measurable G:=pairLabelAttempt_measurable j.2 i.2
  let U(p:ℝ×ℝ):ℝ:=p.2+palmOnset w.1 j.1-palmOnset w.1 i.1
  have hU:Measurable U:=(measurable_snd.add_const _).sub_const _
  let T(p:ℝ×ℝ):ℝ×ℝ:=(p.1,U p)
  have hT:Measurable T:=measurable_fst.prodMk hU
  change Measurable (G∘T)
  exact hG.comp hT

lemma pairTerminalKernel_integral (w:RenewalPhase) (i:WindowIndex) {h:ℝ}
    (hh:h∈Ioo (0:ℝ) 1) {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairTerminalKernel w (pairOpenState w i.1 i.2 h))=
      ∑'j:WindowIndex,∫⁻r,pairClosedWindowKernel w i j h r*g (pairAgeState w j.1 j.2 r)∂closedResidualVolume w j := by
  unfold pairTerminalKernel
  have he:=actual_pair_attempt_transport false w i.1 i.2 hh
  simp only [if_neg (by decide : false≠true)] at he
  rw [he,lintegral_add_measure,
    actual_pair_closedAttempt_integral w i.1 i.2 false h hg,
    actual_pair_closedAttempt_integral w i.1 i.2 true h hg,
    ENNReal.tsum_prod']
  simp only [tsum_fintype,Fintype.sum_bool,pairClosedWindowKernel,closedResidualVolume]
  rw [←ENNReal.tsum_add]
  apply tsum_congr
  intro j
  exact add_comm _ _

theorem pastAndPresentWindow_tsum (j:ℤ) {f:ℤ→ℝ≥0∞} (h0:∀i,j< i→f i=0) :
    (∑'i:ℤ,f i)=∑'k:ℕ,f (j-(k:ℤ)) := by
  let e : ℕ≃{i:ℤ//i≤ j} := {
    toFun k:=⟨j-(k:ℤ),by omega⟩
    invFun i:=(j-i.val).toNat
    left_inv k:=by
      change (j-(j-(k:ℤ))).toNat=k
      have h:j-(j-(k:ℤ))=(k:ℤ):=by ring
      rw [h,Int.toNat_natCast]
    right_inv i:=by
      apply Subtype.ext
      have hi:0≤ j-i.val:=by omega
      simp only [Int.toNat_of_nonneg hi]
      omega }
  have hSupp:Function.support f⊆{i:ℤ|i≤ j}:=by intro i hi;exact le_of_not_gt (fun h=>hi (h0 _ h))
  calc
    _=∑'i:{i:ℤ//i≤ j},f i := (tsum_subtype_eq_of_support_subset hSupp).symm
    _=_ := (e.tsum_eq (fun i=>f i.val)).symm

def pairClosedReturn (A:Bool→ℤ→ℝ→ℝ≥0∞) (ω:RenewalSample)
    (dest:Bool) (j:ℤ) (r:ℝ) : ℝ≥0∞ :=
  ∑'k:ℕ,∫⁻h in Ioo (0:ℝ) 1,
    pairLabelAttempt dest false h (actualPairReceivedAge ω (j-(k:ℤ)) j r)*A false (j-(k:ℤ)) h+
    pairLabelAttempt dest true h (actualPairReceivedAge ω (j-(k:ℤ)) j r)*A true (j-(k:ℤ)) h

lemma later_release_cannot_terminal (w:RenewalPhase) (i j:WindowIndex) (hij:j.1< i.1)
    (h:ℝ) {r:ℝ} (hr:r∈actualPairClosedAge w.1 j.1) : pairClosedWindowKernel w i j h r=0 := by
  unfold pairClosedWindowKernel
  apply pairLabelAttempt_nonpos
  have hm := (palmOnset_strictMono w.1).monotone (show j.1+1≤ i.1 by omega)
  rw [palmOnset_succ] at hm
  unfold actualPairReceivedAge
  linarith [hr.2]

lemma pair_closed_return_reindexed (A:Bool→ℤ→ℝ→ℝ≥0∞) (w:RenewalPhase)
    (hA:∀i j,Measurable (A i j)) (j:WindowIndex) {r:ℝ}
    (hr:r∈actualPairClosedAge w.1 j.1) :
    (∑'i:WindowIndex,∫⁻h,pairClosedWindowKernel w i j h r*A i.2 i.1 h∂unitResidualVolume)=
      pairClosedReturn A w.1 j.2 j.1 r := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,Fintype.sum_bool]
  have hLate (i:ℤ) (hi:j.1< i) (side:Bool) :
      (∫⁻h,pairClosedWindowKernel w (i,side) j h r*A side i h∂unitResidualVolume)=0 := by
    simp_rw [later_release_cannot_terminal w (i,side) j hi _ hr,zero_mul,lintegral_zero]
  rw [pastAndPresentWindow_tsum j.1 (h0:=fun i hi=>by simp only [hLate i hi true,hLate i hi false,add_zero])]
  unfold pairClosedReturn
  apply tsum_congr
  intro k
  let i:=j.1-(k:ℤ)
  let t:=actualPairReceivedAge w.1 i j.1 r
  have h0:Measurable (fun h=>pairLabelAttempt j.2 false h t*A false i h) :=
    ((pairLabelAttempt_measurable j.2 false).comp (measurable_id.prodMk measurable_const)).mul (hA false _)
  have h1:Measurable (fun h=>pairLabelAttempt j.2 true h t*A true i h) :=
    ((pairLabelAttempt_measurable j.2 true).comp (measurable_id.prodMk measurable_const)).mul (hA true _)
  change (∫⁻h,pairLabelAttempt j.2 true h t*A true i h∂unitResidualVolume)+
    (∫⁻h,pairLabelAttempt j.2 false h t*A false i h∂unitResidualVolume)=_
  rw [add_comm,←lintegral_add_left h0]
  rfl

lemma pairClosedReturn_fixed_measurable (A:Bool→ℤ→ℝ→ℝ≥0∞) (ω:RenewalSample)
    (hA:∀i j,Measurable (A i j)) (side:Bool) (j:ℤ) :
    Measurable (pairClosedReturn A ω side j) := by
  unfold pairClosedReturn
  apply Measurable.tsum
  intro k
  let G (p:ℝ×ℝ):=(p.2,actualPairReceivedAge ω (j-(k:ℤ)) j p.1)
  have hG:Measurable G:=measurable_snd.prodMk ((measurable_fst.add_const _).sub_const _)
  exact ((((pairLabelAttempt_measurable side false).comp hG).mul
    ((hA false _).comp measurable_snd)).add
      (((pairLabelAttempt_measurable side true).comp hG).mul
        ((hA true _).comp measurable_snd))).lintegral_prod_right'

def pairClosedWeightMeasure (w:RenewalPhase) (A:Bool→ℤ→ℝ→ℝ≥0∞) : Measure RenewalReleaseState :=
  Measure.sum (fun j:WindowIndex=>Measure.map (pairAgeState w j.1 j.2)
    ((closedResidualVolume w j).withDensity (A j.2 j.1)))

theorem pairClosedWeightMeasure_integral (w:RenewalPhase) (A:Bool→ℤ→ℝ→ℝ≥0∞)
    (hA:∀i j,Measurable (A i j)) {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairClosedWeightMeasure w A)=
      ∑'j:WindowIndex,∫⁻r,A j.2 j.1 r*g (pairAgeState w j.1 j.2 r)∂closedResidualVolume w j := by
  unfold pairClosedWeightMeasure
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro j
  rw [lintegral_map hg (pairAgeState_measurable w j.1 j.2)]
  let H:=g∘pairAgeState w j.1 j.2
  have hH:Measurable H:=hg.comp (pairAgeState_measurable w j.1 j.2)
  change (∫⁻r,H r∂(closedResidualVolume w j).withDensity (A j.2 j.1))=∫⁻r,A j.2 j.1 r*H r∂closedResidualVolume w j
  exact lintegral_withDensity_eq_lintegral_mul _ (hA j.2 j.1) hH

theorem actual_pair_terminal_flow (w:RenewalPhase) (A:Bool→ℤ→ℝ→ℝ≥0∞)
    (hA:∀i j,Measurable (A i j)) :
    (pairReleaseWeightMeasure w A).bind (pairTerminalKernel w)=
      pairClosedWeightMeasure w (fun i j h=>pairClosedReturn A w.1 i j h) := by
  apply Measure.ext_of_lintegral
  intro g hg
  let Q (s:RenewalReleaseState):=∫⁻t,g t∂pairTerminalKernel w s
  have hQ:Measurable Q := (hg.comp measurable_snd).lintegral_kernel_prod_right'
  rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable hg.aemeasurable]
  change (∫⁻s,Q s∂pairReleaseWeightMeasure w A)=_
  rw [pairReleaseWeightMeasure_integral w A hA hQ,
    pairClosedWeightMeasure_integral w _ (pairClosedReturn_fixed_measurable A w.1 hA) hg]
  let G (j:WindowIndex) (t:ℝ) := g (pairAgeState w j.1 j.2 t)
  have hG (j:WindowIndex):Measurable (G j):=hg.comp (pairAgeState_measurable _ _ _)
  have hTon := actual_window_Tonelli_variable_target (closedResidualVolume w)
    (fun i:WindowIndex=>A i.2 i.1)
    (pairClosedWindowKernel w) G (fun i=>hA i.2 i.1) (pairClosedWindowKernel_measurable w) hG
  have hLeft (i:WindowIndex) :
      (∫⁻h,A i.2 i.1 h*Q (pairOpenState w i.1 i.2 h)∂unitResidualVolume)=
        ∫⁻h,A i.2 i.1 h*(∑'j:WindowIndex,∫⁻t,pairClosedWindowKernel w i j h t*G j t∂closedResidualVolume w j)∂unitResidualVolume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with h hh
    rw [show Q (pairOpenState w i.1 i.2 h)=_ from pairTerminalKernel_integral w i hh hg]
  simp_rw [hLeft]
  rw [hTon]
  apply tsum_congr
  intro j
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
  change _=pairClosedReturn A w.1 j.2 j.1 r*G j r
  rw [pair_closed_return_reindexed A w hA j hr,mul_comm]

end Caloric.Actual
