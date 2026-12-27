import Caloric.ActualPairFullPureOutput
import Caloric.ActualRenewalTransport

/-! True stationary output densities on the original physical clock.
Changing the phase changes only the time origin/Palm index. This
identifies the actual pure-output measure (including immediate closed
contacts) with its measurable time density for each label. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real

def pairPhaseDensity (side:Bool) (w:RenewalPhase) (t:ℝ) : ℝ≥0∞ :=
  let v:=renewalPhaseShift t w
  actualPairClosedOutput v.1 0 side (v.2-1)

lemma actualPairClosedOutput_shift (ω:RenewalSample) (k j:ℤ) (side:Bool) (r:ℝ) :
    actualPairClosedOutput (palmShift k ω) j side r=actualPairClosedOutput ω (j+k) side r := by
  have hSum:(∑'l:ℕ,actualPairOneReleaseOutput (palmShift k ω) (j-(l:ℤ)) side (actualPairReceivedAge (palmShift k ω) (j-(l:ℤ)) j r))=
      ∑'l:ℕ,actualPairOneReleaseOutput ω (j+k-(l:ℤ)) side (actualPairReceivedAge ω (j+k-(l:ℤ)) (j+k) r) := by
    apply tsum_congr
    intro l
    rw [actualPairOneReleaseOutput_shift,actualPairReceivedAge_shift,
      show j-(l:ℤ)+k=j+k-(l:ℤ) by ring]
  unfold actualPairClosedOutput actualPairClosedAge
  rw [renewalGap_shift,hSum]

lemma pairPhaseDensity_measurable (side:Bool) :
    Measurable (fun p:RenewalPhase×ℝ=>pairPhaseDensity side p.1 p.2) := by
  let P (p:ℝ×RenewalPhase):=renewalPhaseShift p.1 p.2
  have hP:Measurable P:=renewalPhaseShift_joint_measurable
  let S (p:RenewalPhase×ℝ):ℝ×RenewalPhase:=(p.2,p.1)
  have hS:Measurable S:=measurable_snd.prodMk measurable_fst
  let F:=P∘S
  have hF:Measurable F:=hP.comp hS
  let G (p:RenewalSample×ℝ):=actualPairClosedOutput p.1 0 side p.2
  have hG:Measurable G:=actualPairClosedOutput_measurable 0 side
  let T(p:RenewalPhase×ℝ):RenewalSample×ℝ:=( (F p).1,(F p).2-1 )
  have hT:Measurable T:=hF.fst.prodMk (hF.snd.sub_const 1)
  change Measurable (G∘T)
  exact hG.comp hT

lemma pairPhaseDensity_time_measurable (w:RenewalPhase) (side:Bool) :
    Measurable (pairPhaseDensity side w) := by
  let G(p:RenewalPhase×ℝ):=pairPhaseDensity side p.1 p.2
  have hG:Measurable G:=pairPhaseDensity_measurable side
  let T(t:ℝ):RenewalPhase×ℝ:=(w,t)
  have hT:Measurable T:=measurable_const.prodMk measurable_id
  change Measurable (G∘T)
  exact hG.comp hT

lemma pairPhaseDensity_phase_measurable (t:ℝ) (side:Bool) :
    Measurable (fun w=>pairPhaseDensity side w t) := by
  let G(p:RenewalPhase×ℝ):=pairPhaseDensity side p.1 p.2
  have hG:Measurable G:=pairPhaseDensity_measurable side
  let T(w:RenewalPhase):RenewalPhase×ℝ:=(w,t)
  have hT:Measurable T:=measurable_id.prodMk measurable_const
  change Measurable (G∘T)
  exact hG.comp hT

/-- Literal translation covariance; valid for every phase, no
stationary independence hypothesis. -/
theorem pairPhaseDensity_covariance (w:RenewalPhase) (h t:ℝ) (side:Bool) :
    pairPhaseDensity side (renewalPhaseShift h w) t=pairPhaseDensity side w (h+t) := by
  unfold pairPhaseDensity
  rw [renewalPhaseShift_add]

lemma pairPhaseDensity_cycle_formula (w:RenewalPhase) (t:ℝ) (side:Bool) :
    pairPhaseDensity side w t=actualPairClosedOutput w.1 (palmCycle w.1 (w.2+t)) side
      (t-(renewalOnset w (palmCycle w.1 (w.2+t))+1)) := by
  unfold pairPhaseDensity renewalPhaseShift renewalBranch
  rw [actualPairClosedOutput_shift,zero_add]
  congr 1
  unfold renewalOnset
  ring

lemma pairPhaseDensity_on_closed (w:RenewalPhase) (j:ℤ) (side:Bool) {t:ℝ}
    (ht:t∈pairAbsoluteClosed w j) : pairPhaseDensity side w t=
      actualPairClosedOutput w.1 j side (t-(renewalOnset w j+1)) := by
  have hj:palmCycle w.1 (w.2+t)=j := by
    apply (palmCycle_eq_iff _ _ _).2
    unfold pairAbsoluteClosed renewalOnset at ht
    constructor <;> linarith [ht.1,ht.2]
  rw [pairPhaseDensity_cycle_formula,hj]

lemma pairPhaseDensity_zero_off_closed (w:RenewalPhase) (side:Bool) {t:ℝ}
    (ht:t∉⋃ j:ℤ,pairAbsoluteClosed w j) : pairPhaseDensity side w t=0 := by
  rw [pairPhaseDensity_cycle_formula]
  let j:=palmCycle w.1 (w.2+t)
  have hEq:j=palmCycle w.1 (w.2+t):=rfl
  rw [←hEq]
  unfold actualPairClosedOutput
  apply if_neg
  intro h
  apply ht
  refine mem_iUnion.mpr ⟨j,?_⟩
  unfold actualPairClosedAge at h
  simp only [pairAbsoluteClosed,renewalOnset,mem_Ioo] at h ⊢
  rw [palmOnset_succ]
  constructor <;> linarith [h.1,h.2]

def pairLabelTimeMeasure (w:RenewalPhase) (side:Bool) : Measure ℝ :=
  volume.withDensity (pairPhaseDensity side w)

def pairPureDensityMeasure (w:RenewalPhase) : Measure RenewalReleaseState :=
  Measure.map (fun t:ℝ=>(t,pairPoint false)) (pairLabelTimeMeasure w false)+
    Measure.map (fun t:ℝ=>(t,pairPoint true)) (pairLabelTimeMeasure w true)

lemma pairPhaseDensity_closed_integral (w:RenewalPhase) (side:Bool)
    {g:ℝ→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻t,pairPhaseDensity side w t*g t)=∑' j:ℤ,
      ∫⁻r in actualPairClosedAge w.1 j,actualPairClosedOutput w.1 j side r*g (renewalOnset w j+1+r) := by
  let U:=⋃j:ℤ,pairAbsoluteClosed w j
  have hU:MeasurableSet U:=MeasurableSet.iUnion (fun _=>measurableSet_Ioo)
  let F (t:ℝ):=pairPhaseDensity side w t*g t
  have hF:Measurable F:=(pairPhaseDensity_time_measurable w side).mul hg
  have he:U.indicator F=F := by
    funext t
    by_cases ht:t∈U
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht]
      unfold F
      rw [pairPhaseDensity_zero_off_closed w side ht,zero_mul]
  change (∫⁻t,F t)=_
  rw [←he,lintegral_indicator hU]
  unfold U
  rw [lintegral_iUnion (fun j=>show MeasurableSet (pairAbsoluteClosed w j) from measurableSet_Ioo) (pairAbsoluteClosed_disjoint w)]
  apply tsum_congr
  intro j
  have hEnd:renewalOnset w j+1+(renewalGap w.1 j-1)=renewalOnset w (j+1) := by
    unfold renewalOnset
    rw [palmOnset_succ]
    ring
  unfold pairAbsoluteClosed
  rw [←hEnd,lintegral_translated_open_interval _ _ hF]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
  unfold F
  have hT:renewalOnset w j+1+r∈pairAbsoluteClosed w j := by
    unfold pairAbsoluteClosed
    rw [←hEnd]
    constructor <;> linarith [hr.1,hr.2]
  rw [pairPhaseDensity_on_closed w j side hT]
  congr 2
  ring

/-- Actual pure input has the true two time-density outputs, without
regularizing or dropping the immediate diagonal part. -/
theorem actual_pair_output_time_density (w:RenewalPhase) :
    renewalFullOutputMeasure physicalPair w pairPureLebesgueInput=pairPureDensityMeasure w := by
  rw [actual_pair_full_pure_output w]
  apply Measure.ext_of_lintegral
  intro g hg
  let B (i:Bool) (j:ℤ) (r:ℝ):=actualPairClosedOutput w.1 j i r
  have hB(i:Bool)(j:ℤ):Measurable (B i j):=(actualPairClosedOutput_measurable j i).comp (measurable_const.prodMk measurable_id)
  change (∫⁻s,g s∂pairClosedWeightMeasure w B)=_
  rw [pairClosedWeightMeasure_integral w B hB hg,ENNReal.tsum_prod']
  simp only [tsum_fintype,Fintype.sum_bool]
  have hSide(side:Bool): (∫⁻s,g s∂Measure.map (fun t:ℝ=>(t,pairPoint side)) (pairLabelTimeMeasure w side))=
      ∑'j:ℤ,∫⁻r in actualPairClosedAge w.1 j,actualPairClosedOutput w.1 j side r*g (pairAgeState w j side r) := by
    let T(t:ℝ):RenewalReleaseState:=(t,pairPoint side)
    have hT:Measurable T:=measurable_id.prodMk measurable_const
    let G:=g∘T
    have hG:Measurable G:=hg.comp hT
    change (∫⁻s,g s∂Measure.map T (pairLabelTimeMeasure w side))=_
    rw [lintegral_map hg hT]
    change (∫⁻t,G t∂volume.withDensity (pairPhaseDensity side w))=_
    rw [lintegral_withDensity_eq_lintegral_mul _ (pairPhaseDensity_time_measurable w side) hG]
    change (∫⁻t,pairPhaseDensity side w t*G t)=_
    exact pairPhaseDensity_closed_integral w side hG
  unfold pairPureDensityMeasure
  rw [lintegral_add_measure,hSide false,hSide true,←ENNReal.tsum_add]
  apply tsum_congr
  intro j
  change (∫⁻r in actualPairClosedAge w.1 j,B true j r*g (pairAgeState w j true r))+
    (∫⁻r in actualPairClosedAge w.1 j,B false j r*g (pairAgeState w j false r))=_
  exact add_comm _ _

/-- In the typical closure cycle the actual density at elapsed age r
is exactly the recorded closure-age formula; the last open window
contributes zero. -/
lemma pairPhaseDensity_palm_closure (ω:RenewalSample) {r:ℝ}
    (hr:r∈Ioc 0 (renewalGap ω 0)) (side:Bool) :
    pairPhaseDensity side (ω,0) (r+1)=actualPairClosedOutput ω 0 side r := by
  by_cases hc:r<renewalGap ω 0-1
  · have ht:r+1∈pairAbsoluteClosed (ω,0) 0 := by
      unfold pairAbsoluteClosed renewalOnset
      rw [palmOnset_zero,show (0:ℤ)+1=1 by norm_num,show (1:ℤ)=0+1 by norm_num,
        palmOnset_succ,palmOnset_zero]
      simp only [sub_zero,zero_add]
      constructor <;> linarith [hr.1]
    rw [pairPhaseDensity_on_closed (ω,0) 0 side ht]
    unfold renewalOnset
    rw [palmOnset_zero]
    congr 1
    ring
  · have hAge:¬r∈actualPairClosedAge ω 0:=fun h=>hc h.2
    unfold actualPairClosedOutput
    rw [if_neg hAge]
    let v:=renewalPhaseShift (r+1) (ω,0)
    have hCov : pairPhaseDensity side v 0=pairPhaseDensity side (ω,0) (r+1) := by
      simpa only [add_zero] using pairPhaseDensity_covariance (ω,0) (r+1) 0 side
    rw [←hCov]
    have hv:=renewalPhaseShift_phase (r+1) (ω,0)
    have hCycle:palmCycle ω (0+(r+1))=1 := by
      apply (palmCycle_eq_iff _ _ _).2
      have h1:palmOnset ω 1=renewalGap ω 0:=by simpa [palmOnset_zero] using palmOnset_succ ω 0
      have h2:palmOnset ω 2=renewalGap ω 0+renewalGap ω 1 := by
        calc
          _=palmOnset ω (1+1):=rfl
          _=_ := by rw [palmOnset_succ,h1]
      rw [h1,show (1:ℤ)+1=2 by norm_num,h2]
      constructor
      · linarith
      · linarith [hr.2,renewalGap_ge ω 1]
    have hV: v.2≤1 := by
      unfold v renewalPhaseShift renewalBranch
      change 0+(r+1)-palmOnset ω (palmCycle ω (0+(r+1)))≤1
      rw [hCycle,show (1:ℤ)=0+1 by norm_num,palmOnset_succ,palmOnset_zero]
      linarith [hr.2]
    have hc0:palmCycle v.1 v.2=0 := (palmCycle_eq_iff _ _ _).2 (by
      rw [palmOnset_zero,show (0:ℤ)+1=1 by norm_num,show (1:ℤ)=0+1 by norm_num,
        palmOnset_succ,palmOnset_zero,zero_add];exact hv)
    change pairPhaseDensity side v 0=0
    rw [pairPhaseDensity_cycle_formula,add_zero,hc0]
    unfold actualPairClosedOutput renewalOnset
    rw [palmOnset_zero]
    apply if_neg
    intro h
    linarith [h.1,hV]

end Caloric.Actual
