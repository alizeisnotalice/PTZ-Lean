import Caloric.ActualWindowFailureMarkov
import Caloric.ActualSourceOuterFaceReflection

/-! Literal inward time-face immediate return. At a boundary
time -1 in the forward clock, arbitrarily many complete true
temporal strips lie in every positive interval, and each test
uses its own actual deterministic stopped past. Their chronological
order is the descending original dyadic strip index, not an
independence model. Outward time motion is immediate by the box.
Source-only pending actual geometry. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1800000

theorem actual_source_time_inward_immediate {n:ℕ}
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    (z:SpaceTime (n+1))(hz:timeValue z.2= -1):
    wienerMeasure (n+1) (actualImmediateReturn .forward (sourceBoundedDomain D) z)=1:=by
  let Ω:=sourceBoundedDomain (n:=n) D
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hD hX hT
  have hC:Ωᶜ.Nonempty:=by
    refine ⟨z,?_⟩
    intro h
    have hBox:|timeValue z.2|<1:=(sourceBoundedDomain_subset_box D h).2
    rw [hz] at hBox
    norm_num at hBox
  apply actualImmediateReturn_of_small_hits (c:=.forward) hΩ hC z (q:=1) zero_lt_one
  intro δ hδ
  let P:=wienerMeasure (n+1)
  let E:=actualPositiveHit .forward Ω z δ
  have hE:MeasurableSet E:=actualPositiveHit_measurable hΩ hC z hδ
  have hLimit:Tendsto (fun j=>1-sourceStripBase j) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub sourceStripBase_tendsto
  obtain ⟨j0,hj0⟩:=eventually_atTop.1
    (hLimit.eventually (gt_mem_nhds (show 0<(δ:ℝ) from hδ)))
  have hFail(N:ℕ):P Eᶜ≤(1-(1/8192:ℝ≥0∞))^N:=by
    let j(k:ℕ):ℕ:=j0+N-1-k
    let I(k:ℕ):SourceStripIndex n:=(false,j k,none)
    let C (k:ℕ):Set (SpaceTime (n+1)):=sourceFullStripObstacle D (I k)
    let u(k:ℕ):ℝ≥0:=Real.toNNReal (1-sourceStripBase (j k+1))
    let v(k:ℕ):ℝ≥0:=sourceStripWidth (j k)
    have hu(k:ℕ):(u k:ℝ)=1-sourceStripBase (j k+1):=
      Real.coe_toNNReal _ (sub_nonneg.mpr (sourceStripBase_bounds _).2.le)
    have huP(k:ℕ):0<u k:=Real.toNNReal_pos.mpr (sub_pos.mpr (sourceStripBase_bounds _).2)
    have hU(k:ℕ):((u k+v k:ℝ≥0):ℝ)=1-sourceStripBase (j k):=by
      rw [NNReal.coe_add,hu]
      have h:=sourceStripBase_width (j k)
      change _+(sourceStripWidth (j k):ℝ)=_
      linarith
    have hOrder:∀m k,m<k→k<N→u m+v m≤u k:=by
      intro m k hm hk
      have hj:j k+1≤j m:=by unfold j;omega
      have hR:=sourceStripBase_mono hj
      apply NNReal.coe_le_coe.mp
      rw [hU,hu]
      linarith
    have hCclosed(k:ℕ):IsClosed (C k):=sourceFullStripObstacle_closed hD hX hT _
    have hQ(k:ℕ)(y:Spatial (n+1)):(1/8192:ℝ≥0∞)≤P
        {p|exitTime .forward (C k)ᶜ (y,timeMake (clockTime .forward (timeValue z.2) (u k))) p≤(v k:ℝ≥0∞)}:=by
      let ℓ:=v k/16
      have hℓ:0<ℓ:=by unfold ℓ v;exact div_pos (sourceStripWidth_pos _) (by norm_num)
      have hTest:=actualSourceScaledPeriodic_fourteen (0:Fin (n+1)) (pow_pos hℓ 2) 0 hD hX hT hBase .forward
        (y,timeMake (clockTime .forward (timeValue z.2) (u k)))
      change (1/8192:ℝ≥0∞)≤P {p|exitTime .forward (C k)ᶜ _ p≤((ℓ^2*14:ℝ≥0):ℝ≥0∞)}
        at hTest
      apply hTest.trans
      apply measure_mono
      intro p hp
      change exitTime .forward (C k)ᶜ _ p≤((ℓ^2*14:ℝ≥0):ℝ≥0∞) at hp
      change exitTime .forward (C k)ᶜ _ p≤(v k:ℝ≥0∞)
      apply hp.trans
      apply ENNReal.coe_le_coe.mpr
      have hW1:v k≤1:=sourceStripWidth_le_one _
      have hW0:0<v k:=sourceStripWidth_pos _
      unfold ℓ
      apply NNReal.coe_le_coe.mp
      push_cast
      have h1:(v k:ℝ)≤1:=by exact_mod_cast hW1
      have h0:0≤(v k:ℝ):=(v k).2
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) h0]
    have hCn(k:ℕ):(C k).Nonempty:=by
      by_contra! h
      have he:C k=∅:=h
      have hh:=hQ k 0
      rw [he] at hh
      have hEmpty:{p:SpatialPath (n+1)|exitTime .forward (∅:Set (SpaceTime (n+1)))ᶜ
          (0,timeMake (clockTime .forward (timeValue z.2) (u k))) p≤(v k:ℝ≥0∞)}=∅:=by
        ext p
        simp [exitTime,hitTimes,ENNReal.coe_ne_top]
      rw [hEmpty,measure_empty] at hh
      norm_num at hh
    have hGeo:=actual_window_failures_geometric .forward C hCclosed hCn z u v N hOrder
      (q:=1/8192) (fun k _ y=>hQ k y) N le_rfl
    apply (measure_mono ?_).trans hGeo
    intro p hp
    apply mem_iInter.2
    intro k
    by_cases hk:k<N
    · simp only [if_pos hk,mem_compl_iff]
      intro hHit
      obtain ⟨t,ht,hDHit⟩:=hHit
      have htP:0<t:=(huP k).trans_le ht.1
      have hk0:j0≤j k:=by unfold j;omega
      have hδR:1-sourceStripBase (j k)≤(δ:ℝ):=by
        have h:1-sourceStripBase (j k)<(δ:ℝ):=hj0 _ hk0
        exact h.le
      have htδ:t≤δ:=by
        apply NNReal.coe_le_coe.mp
        exact (show (t:ℝ)≤((u k+v k:ℝ≥0):ℝ) by exact_mod_cast ht.2).trans
          (hU k ▸ hδR)
      have hTime:trajectory .forward z p t∈sourceStripClosed (I k):=by
        change timeValue z.2+(t:ℝ)∈Icc (-sourceStripBase (j k+1)) (-sourceStripBase (j k))
        rw [hz]
        have h1:(u k:ℝ)≤(t:ℝ):=by exact_mod_cast ht.1
        have h2:(t:ℝ)≤((u k+v k:ℝ≥0):ℝ):=by exact_mod_cast ht.2
        rw [hu] at h1
        rw [hU] at h2
        exact ⟨by linarith,by linarith⟩
      apply hp
      refine ⟨t,htP,htδ,?_⟩
      intro hIn
      exact (sourceBoundedDomain_active D (I k) ⟨hIn,hTime⟩) (not_not.mp hDHit)
    · simp [hk]
  have hGeom:Tendsto (fun N:ℕ=>(1-(1/8192:ℝ≥0∞))^N) atTop (𝓝 0):=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by norm_num))
  have hZero:P Eᶜ=0:=le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hGeom hFail) zero_le
  have hComp:=measure_compl (μ:=P) hE (measure_ne_top _ _)
  rw [hZero,measure_univ] at hComp
  exact tsub_eq_zero_iff_le.mp hComp.symm

end Caloric.Actual
