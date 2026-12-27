import Caloric.ActualImmediateReturn
import Caloric.ActualDelayedHitDensity

/-! Genuine regular point exit-time concentration, from nearby poles.
Use absolute physical time to align the future hit events. Only the
lower Fatou consequence of Gaussian total variation is needed.
Earlier exits already satisfy the target bound, so no survival
conditioning enters the proof. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1600000

def actualCompactLagHit {n:ℕ}(c:Clock)(Ω:Set (SpaceTime n))(z:SpaceTime n)(b δ:ℝ≥0):Set (SpatialPath n):=
  {p|∃t∈Icc b δ,t∈hitTimes c Ω z p}

theorem actualCompactLagHit_measurable {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n){b δ:ℝ≥0}(h:b≤δ):
    MeasurableSet (actualCompactLagHit c Ω z b δ):=by
  have hEq:actualCompactLagHit c Ω z b δ=coordPast δ ⁻¹' pastIntervalHitEvent c Ω z δ b δ h le_rfl:=by
    ext p
    exact (pastIntervalHitEvent_iff_hit hΩ hC z δ b δ h le_rfl p).symm
  rw [hEq]
  exact coordPast_measurable δ (pastIntervalHitEvent_measurable c Ω z δ b δ h le_rfl)

theorem actualCompactLagHit_delayed_eq {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n){b δ:ℝ≥0}(h:b≤δ):
    actualCompactLagHit c Ω z b δ=
      {p|exitTime c Ω (trajectory c z p b) (spatialPathShift b p)≤((δ-b:ℝ≥0):ℝ≥0∞)}:=by
  ext p
  constructor
  · rintro ⟨t,ht,hHit⟩
    apply (exitTime_le_iff_hit hΩ _ _ _).2
    refine ⟨t-b,tsub_le_tsub_right ht.2 _,?_⟩
    change trajectory c (trajectory c z p b) (spatialPathShift b p) (t-b)∉Ω
    rw [←actual_trajectory_restart,add_tsub_cancel_of_le ht.1]
    exact hHit
  · intro hp
    obtain ⟨t,ht,hHit⟩:=(exitTime_le_iff_hit hΩ _ _ _).1 hp
    have hUpper:b+t≤δ:=by
      calc
        _≤b+(δ-b):=add_le_add le_rfl ht
        _=_:=add_tsub_cancel_of_le h
    refine ⟨b+t,⟨le_add_of_nonneg_right (zero_le),hUpper⟩,?_⟩
    change trajectory c z p (b+t)∉Ω
    rwa [actual_trajectory_restart]

theorem actualRegular_has_early_test {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n)
    (hReg:wienerMeasure n (actualImmediateReturn c Ω z)=1)
    {δ:ℝ≥0}(hδ:0<δ){a:ℝ≥0∞}(ha:a<1):
    ∃b:ℝ≥0,0<b∧b≤δ∧a<
      wienerMeasure n (actualCompactLagHit c Ω z b δ):=by
  let b(j:ℕ):ℝ≥0:=min δ (actualHorizon j)
  have hb(j:ℕ):0<b j:=lt_min hδ (actualHorizon_pos j)
  have hbd(j:ℕ):b j≤δ:=min_le_left _ _
  let E(j:ℕ):Set (SpatialPath n):=actualCompactLagHit c Ω z (b j) δ
  have hM(j:ℕ):MeasurableSet (E j):=actualCompactLagHit_measurable hΩ hC z (hbd j)
  have hMono:Monotone E:=by
    intro j k hjk p hp
    obtain ⟨t,ht,hHit⟩:=hp
    exact ⟨t,⟨(min_le_min le_rfl (actualHorizon_antitone hjk)).trans ht.1,ht.2⟩,hHit⟩
  have hSub:actualImmediateReturn c Ω z⊆⋃j,E j:=by
    intro p hp
    obtain ⟨t,ht,htδ,hHit⟩:=hp δ hδ
    obtain ⟨j,hj⟩:=actualHorizon_small ht
    exact mem_iUnion.2 ⟨j,⟨t,⟨(min_le_right _ _).trans hj,htδ⟩,hHit⟩⟩
  have hOne:(1:ℝ≥0∞)≤⨆j,wienerMeasure n (E j):=by
    rw [←hMono.measure_iUnion]
    exact hReg ▸ measure_mono hSub
  obtain ⟨j,hj⟩:=lt_iSup_iff.mp (ha.trans_le hOne)
  exact ⟨b j,hb j,hbd j,hj⟩

def alignedLag (c:Clock)(S T:ℝ):ℝ≥0:=
  Real.toNNReal (match c with | .forward=>S-T | .backward=>T-S)

theorem alignedLag_continuous (c:Clock)(S:ℝ):Continuous (alignedLag c S):=by
  cases c <;> unfold alignedLag <;> fun_prop

theorem alignedLag_at_start (c:Clock)(T:ℝ)(b:ℝ≥0):
    alignedLag c (clockTime c T b) T=b:=by
  cases c <;> unfold alignedLag clockTime <;>
    simp [show T+(b:ℝ)-T=(b:ℝ) by ring,show T-(T-(b:ℝ))=(b:ℝ) by ring]

theorem alignedLag_clock (c:Clock)(S T:ℝ)(hu:0<alignedLag c S T):
    clockTime c T (alignedLag c S T)=S:=by
  cases c
  · have h:0<T-S:=Real.toNNReal_pos.mp hu
    unfold alignedLag clockTime
    rw [Real.coe_toNNReal _ h.le]
    ring
  · have h:0<S-T:=Real.toNNReal_pos.mp hu
    unfold alignedLag clockTime
    rw [Real.coe_toNNReal _ h.le]
    ring

theorem actual_regular_exit_liminf {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n)
    (hReg:wienerMeasure n (actualImmediateReturn c Ω z)=1)
    (zj:ℕ→SpaceTime n)(hz:Tendsto zj atTop (𝓝 z))
    {δ:ℝ≥0}(hδ:0<δ):
    liminf (fun j=>wienerMeasure n {p|exitTime c Ω (zj j) p≤(δ:ℝ≥0∞)}) atTop=1:=by
  apply le_antisymm
  · exact (liminf_le_liminf (Eventually.of_forall fun j=>
      (measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq (liminf_const 1)
  · apply le_of_forall_lt
    intro a ha
    let r:=δ/2
    have hr:0<r:=by unfold r;positivity
    obtain ⟨b,hb,hbr,hTest⟩:=actualRegular_has_early_test hΩ hC z hReg hr ha
    let S:=clockTime c (timeValue z.2) b
    let v:=r-b
    let u(j:ℕ):ℝ≥0:=alignedLag c S (timeValue (zj j).2)
    have hx:Tendsto (fun j=>(zj j).1) atTop (𝓝 z.1):=continuous_fst.continuousAt.tendsto.comp hz
    have hu:Tendsto u atTop (𝓝 b):=by
      have h:=(alignedLag_continuous c S).continuousAt.tendsto.comp
        (continuous_timeValue.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hz))
      rwa [show alignedLag c S (timeValue z.2)=b from alignedLag_at_start c _ b] at h
    have hUp:∀ᶠj in atTop,0<u j∧u j+v≤δ:=by
      have hsum:Tendsto (fun j=>u j+v) atTop (𝓝 r):=by
        have h:Tendsto (fun j=>u j+v) atTop (𝓝 (b+v)):=hu.add tendsto_const_nhds
        rw [show b+v=r from add_tsub_cancel_of_le hbr] at h
        exact h
      have hlt:r<δ:=by unfold r;exact div_lt_self hδ (by norm_num)
      filter_upwards [hu.eventually (lt_mem_nhds hb),hsum.eventually (gt_mem_nhds hlt)] with j hj hj'
      exact ⟨hj,hj'.le⟩
    let g:=actualFutureHitProb c Ω S v
    have hFat:=actualFreeHeat_fatou (fun j=>(zj j).1) u hx hu hb g
      (actualFutureHitProb_measurable hΩ S v) (actualFutureHitProb_le_one c Ω S v)
    have hEval:wienerMeasure n (actualCompactLagHit c Ω z b r)=
        ∫⁻y,g y*actualHeatDensity z.1 y b∂volume:=by
      rw [actualCompactLagHit_delayed_eq hΩ z hbr,actual_delayed_hit_density hΩ z hb v]
    have hLower:∀ᶠj in atTop,(∫⁻y,g y*actualHeatDensity (zj j).1 y (u j)∂volume)≤
        wienerMeasure n {p|exitTime c Ω (zj j) p≤(δ:ℝ≥0∞)}:=by
      filter_upwards [hUp] with j hj
      have hCk:=alignedLag_clock c S (timeValue (zj j).2) hj.1
      change clockTime c (timeValue (zj j).2) (u j)=S at hCk
      have hL:=actual_delayed_hit_le_exit (c:=c) hΩ (zj j) hj.1 v
      rw [hCk] at hL
      apply hL.trans
      apply measure_mono
      intro p hp
      exact hp.trans (ENNReal.coe_le_coe.mpr hj.2)
    rw [hEval] at hTest
    exact hTest.trans_le (hFat.trans (liminf_le_liminf hLower))

end Caloric.Actual
