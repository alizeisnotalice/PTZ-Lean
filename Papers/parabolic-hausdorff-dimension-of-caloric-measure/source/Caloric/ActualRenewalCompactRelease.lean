import Caloric.ActualRenewalPerRelease
import Caloric.ActualRenewalResidualAtTime
import Caloric.ActualFreeReturnTail
import Caloric.ActualInteriorExhaustion

/-! Literal general compact-contact release leg in source Lemma9,
not just the pair subcase. At any actual release x ∈ C, the first
static return to C after the window is closed is no later than the
true return to x. Every real accepted-clock onset gap is ≥26 and
open window length is one. Consequently another release requires
waiting at least 25 after this closure. Exact signed point return
tail and actual Gaussian displacement yield probability <1/7.
No pointwise claim for the user's full lower proof yet. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

def renewalCompactReturnDomain (C:Set (Spatial 1)):Set (SpaceTime 1):=
  {z|z.1∉C}

theorem renewalCompactReturnDomain_open {C:Set (Spatial 1)}(hC:IsClosed C):
    IsOpen (renewalCompactReturnDomain C):=
  hC.isOpen_compl.preimage continuous_fst

def renewalCompactReturnTime (C:Set (Spatial 1))(z:SpaceTime 1)(p:SpatialPath 1):ℝ≥0∞:=
  exitTime .forward (renewalCompactReturnDomain C) z p

theorem renewalCompactReturnTime_joint_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    Measurable (fun v:SpaceTime 1×SpatialPath 1=>renewalCompactReturnTime C v.1 v.2):=
  actual_exitTime_joint_measurable (renewalCompactReturnDomain_open hC)

theorem renewalCompactReturnTime_le_point {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(z:SpaceTime 1)(p:SpatialPath 1):
    renewalCompactReturnTime C z p≤pointReturnTime x z p:=by
  apply exitTime_mono_domain (renewalCompactReturnDomain_open hC) (pointReturnDomain_open x) _ z p
  intro y hy he
  exact hy (by rw [he];exact hx)

theorem renewalCompactReturnTime_finite {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(z:SpaceTime 1):
    ∀ᵐp∂wienerMeasure 1,renewalCompactReturnTime C z p≠⊤:=by
  filter_upwards [actual_point_return_finite x z] with p hp
  exact ne_top_of_le_ne_top hp (renewalCompactReturnTime_le_point hC hx z p)

theorem renewalCompactReturnTime_at_C {C:Set (Spatial 1)}(hC:IsClosed C)
    (z:SpaceTime 1)(p:SpatialPath 1)(h:renewalCompactReturnTime C z p≠⊤):
    (trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1∈C:=by
  have hHit: (renewalCompactReturnTime C z p).toNNReal∈
      hitTimes .forward (renewalCompactReturnDomain C) z p:=
    (exitTime_isLeast (renewalCompactReturnDomain_open hC) h).1
  change ¬((trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1∉C) at hHit
  exact Classical.not_not.mp hHit

/-- At any open observation t the actual closure residual belongs
to (0,1), and all times from closure through closure+25 are closed.
The endpoint +25 is included because the open windows are strict.
This is the deterministic reason why repeated releases are rare. -/
theorem renewal_closed_after_release (w:RenewalPhase)(t:ℝ)
    (hOpen:renewalActualOpenAt t w){u:ℝ}(hu:0≤u)(hu25:u≤25):
    ¬renewalActualOpenAt (t+renewalResidualOpen t w+u) w:=by
  let j:=palmCycle w.1 (w.2+t)
  have hAge:(renewalHistory t w).2=t-renewalOnset w j:=by
    change w.2+t-palmOnset w.1 j=t-(palmOnset w.1 j-w.2)
    ring
  have he:t+renewalResidualOpen t w+u=renewalOnset w j+1+u:=by
    unfold renewalResidualOpen
    rw [hAge]
    ring
  rw [he]
  intro hBad
  unfold renewalActualOpenAt clockOpenWindows at hBad
  obtain ⟨k,hk⟩:=Set.mem_iUnion.mp hBad
  change renewalOnset w k<renewalOnset w j+1+u∧
    renewalOnset w j+1+u<renewalOnset w k+1 at hk
  by_cases hkj:k≤j
  · have hmono:renewalOnset w k≤renewalOnset w j:=by
      unfold renewalOnset
      exact sub_le_sub_right ((palmOnset_strictMono w.1).monotone hkj) _
    linarith [hk.2]
  · have hjk:j<k:=lt_of_not_ge hkj
    have hgap:=palmOnset_gap w.1 hjk
    have hD:(1:ℝ)≤((k-j):ℝ):=by exact_mod_cast (show (1:ℤ)≤k-j by omega)
    unfold renewalOnset at hk
    linarith [hk.1]

/-- Actual same-path static compact hit after real closure placement. -/
def renewalCompactReleaseReturn (C:Set (Spatial 1))(x:Spatial 1)
    (h:ℝ≥0)(p:SpatialPath 1):ℝ≥0∞:=
  renewalCompactReturnTime C (renewalReleasePole x h p) (spatialPathShift h p)

theorem renewalCompactReleaseReturn_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (x:Spatial 1)(h:ℝ≥0):Measurable (renewalCompactReleaseReturn C x h):=by
  have hs:Measurable (fun p:SpatialPath 1=>spatialPathShift h p):=
    (spatialPathShift_joint_continuous 1).measurable.comp
      (measurable_const.prodMk measurable_id)
  let F:SpatialPath 1→SpaceTime 1×SpatialPath 1:=fun p=>(renewalReleasePole x h p,spatialPathShift h p)
  have hF:Measurable F:=(renewalReleasePole_measurable x h).prodMk hs
  change Measurable ((fun v:SpaceTime 1×SpatialPath 1=>renewalCompactReturnTime C v.1 v.2)∘F)
  exact (renewalCompactReturnTime_joint_measurable hC).comp hF

theorem renewalCompactReleaseReturn_le_point {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(h:ℝ≥0)(p:SpatialPath 1):
    renewalCompactReleaseReturn C x h p≤
      pointReturnTime x (renewalReleasePole x h p) (spatialPathShift h p):=
  renewalCompactReturnTime_le_point hC hx _ _

/-- Actual source compact release defect, with exact same
trajectory and first actual static contact of arbitrary closed C.
The bound is valid also when the placement is already in C. -/
theorem renewalCompactRelease_defect_bound {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(h:ℝ≥0)(hh:h≤1){H:ℝ}(hH:0<H):
    (∫p:SpatialPath 1,laplaceDefect H ((h:ℝ≥0∞)+renewalCompactReleaseReturn C x h p)
      ∂wienerMeasure 1)≤(h:ℝ)/H^2+(17/12:ℝ)/H:=by
  let P:=wienerMeasure 1
  let F:SpatialPath 1→ℝ:=fun p=>laplaceDefect H ((h:ℝ≥0∞)+renewalCompactReleaseReturn C x h p)
  let G:SpatialPath 1→ℝ:=fun p=>laplaceDefect H ((h:ℝ≥0∞)+
      pointReturnTime x (renewalReleasePole x h p) (spatialPathShift h p))
  have hF:Measurable F:=(laplaceDefect_measurable H).comp
    (measurable_const.add (renewalCompactReleaseReturn_measurable hC x h))
  have hShift:Measurable (fun p:SpatialPath 1=>spatialPathShift h p):=
    (spatialPathShift_joint_continuous 1).measurable.comp (measurable_const.prodMk measurable_id)
  have hG:Measurable G:=(laplaceDefect_measurable H).comp (measurable_const.add
    ((pointReturnTime_measurable x).comp ((renewalReleasePole_measurable x h).prodMk hShift)))
  have hFi:Integrable F P:=Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun p=>by rw [Real.norm_of_nonneg (laplaceDefect_nonneg _ _)];exact laplaceDefect_le_one _ _)
  have hGi:Integrable G P:=Integrable.of_bound hG.aestronglyMeasurable 1
    (ae_of_all _ fun p=>by rw [Real.norm_of_nonneg (laplaceDefect_nonneg _ _)];exact laplaceDefect_le_one _ _)
  change (∫p,F p ∂P)≤_
  exact (integral_mono hFi hGi (fun p=>laplaceDefect_mono H
      (add_le_add (le_refl _) (renewalCompactReleaseReturn_le_point hC hx h p)))).trans
    (renewalReleaseLeg_actual_path_bound x h hh hH)

/-- The same literal bound in v=λ_k/λ_ℓ units. -/
theorem renewalCompactRelease_defect_v {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(h:ℝ≥0)(hh:h≤1){v:ℝ}(hv:0<v):
    (∫p:SpatialPath 1,laplaceDefect (1/v) ((h:ℝ≥0∞)+renewalCompactReleaseReturn C x h p)
      ∂wienerMeasure 1)≤v^2+(17/12:ℝ)*v:=by
  have hB:=renewalCompactRelease_defect_bound hC hx h hh (one_div_pos.mpr hv)
  have he:(h:ℝ)/(1/v)^2+(17/12:ℝ)/(1/v)=(h:ℝ)*v^2+(17/12:ℝ)*v:=by
    field_simp [hv.ne'] <;> ring
  rw [he] at hB
  have hh':(h:ℝ)≤1:=by exact_mod_cast hh
  exact hB.trans (add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh' (sq_nonneg v)) (le_refl _))

/-- General compact actual static-return tail, conditional at any
arbitrary placement, by the free point x∈C return. -/
theorem renewalCompactReturn_tail {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(z:SpaceTime 1){u:ℝ≥0}(hu:0<u):
    (wienerMeasure 1) {p|(u:ℝ≥0∞)≤renewalCompactReturnTime C z p}≤
      ENNReal.ofReal (|z.1 0-x 0|/(√π*√(u:ℝ))):=by
  have hSub:{p:SpatialPath 1|(u:ℝ≥0∞)≤renewalCompactReturnTime C z p}⊆
      {p|(u:ℝ≥0∞)≤pointReturnTime x z p}:=by
    intro p hp
    exact (show (u:ℝ≥0∞)≤renewalCompactReturnTime C z p from hp).trans
      (renewalCompactReturnTime_le_point hC hx z p)
  exact (measure_mono hSub).trans (actual_pointReturn_tail_bound x z hu)

/-- Actual return time tail along the SAME Brownian path after
closure: true deterministic frame law gives the genuine conditional
static contact law. Exact Gaussian mean and the return-tail theorem
imply the uniform 1/7 retry probability for arbitrary closed C. -/
theorem renewalCompactRelease_return_tail25 {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C){h:ℝ≥0}(hh:0<h)(hh1:h≤1):
    (wienerMeasure 1) {p|(25:ℝ≥0∞)≤renewalCompactReleaseReturn C x h p}≤
        ENNReal.ofReal (2*√(h:ℝ)/(5*π)) ∧
      ENNReal.ofReal (2*√(h:ℝ)/(5*π))<1/7:=by
  let P:=wienerMeasure 1
  let U:SpatialPath 1→StopFrame 1:=fun p=>actualFrame x p h
  let V:SpatialPath 1→StopState 1:=fun p=>actualState x p h
  let A:Set (StopFrame 1):={z|(25:ℝ≥0∞)≤
    renewalCompactReturnTime C (z.1.2,timeMake 0) z.2}
  have hR:Measurable (fun z:StopFrame 1=>renewalCompactReturnTime C (z.1.2,timeMake 0) z.2):=by
    let F:StopFrame 1→SpaceTime 1×SpatialPath 1:=fun z=>((z.1.2,timeMake 0),z.2)
    have hF:Measurable F:=((measurable_fst.snd.prodMk
        (measurable_const:Measurable (fun _:StopFrame 1=>timeMake 0))).prodMk measurable_snd)
    change Measurable ((fun v:SpaceTime 1×SpatialPath 1=>renewalCompactReturnTime C v.1 v.2)∘F)
    exact (renewalCompactReturnTime_joint_measurable hC).comp hF
  have hA:MeasurableSet A:=measurableSet_le
    (measurable_const:Measurable (fun _:StopFrame 1=>(25:ℝ≥0∞))) hR
  have hU:Measurable U:=(actualFrame_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hV:Measurable V:=(actualState_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hLaw:Measure.map U P=(Measure.map V P).prod P:=by
    have h:=deterministic_full_frame_law (wienerLaw_actual 1) x h (A:=univ) MeasurableSet.univ
    simpa only [preimage_univ,Measure.restrict_univ] using h
  have hMix: P {p|(25:ℝ≥0∞)≤renewalCompactReleaseReturn C x h p} =
      ∫⁻p,P {q|(25:ℝ≥0∞)≤renewalCompactReturnTime C (renewalReleasePole x h p) q} ∂P:=by
    change P (U ⁻¹' A)=_
    rw [←Measure.map_apply hU hA,hLaw,Measure.prod_apply hA,
      lintegral_map (measurable_measure_prodMk_left hA) hV] <;> rfl
  refine ⟨?_,?_⟩
  · rw [hMix]
    refine (lintegral_mono (fun p=>renewalCompactReturn_tail hC hx
      (renewalReleasePole x h p) (u:=25) (by norm_num))).trans ?_
    norm_num only [NNReal.coe_ofNat,show √(25:ℝ)=5 by norm_num]
    have hI:Integrable (fun p:SpatialPath 1=>
      |(renewalReleasePole x h p).1 0-x 0|/(√π*5)) P:=
      (renewalReleasePlacement_abs_integrable x h).div_const _
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>by positivity),
      MeasureTheory.integral_div]
    have hAbs:(∫p:SpatialPath 1,|(renewalReleasePole x h p).1 0-x 0| ∂P)=
        2*√(h:ℝ)/√π:=actual_gaussian_release_mean hh x
    rw [hAbs]
    apply ENNReal.ofReal_le_ofReal
    have hPπ:0<π:=pi_pos
    have hSπ:0<√π:=sqrt_pos.mpr hPπ
    field_simp [hPπ.ne',hSπ.ne'] <;> nlinarith [sq_sqrt hPπ.le]
  · have hR:2*√(h:ℝ)/(5*π)<1/7:=geometric_release_scalar (show (0:ℝ)<h from hh)
      (show (h:ℝ)≤1 from hh1)
    rw [show (1/7:ℝ≥0∞)=ENNReal.ofReal (1/7:ℝ) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(7:ℝ))]
      norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1/7:ℝ))).2 hR

/-- Genuine event of another open window at the next finite static
contact, after a release at t. This uses true open-window phase and
actual same-path compact return, not a proposed success probability. -/
def renewalCompactReleaseAgain (C:Set (Spatial 1))(w:RenewalPhase)(t:ℝ)(x:Spatial 1)
    (h:ℝ≥0):Set (SpatialPath 1):=
  {p|renewalCompactReleaseReturn C x h p≠⊤∧
    renewalActualOpenAt (t+(h:ℝ)+(renewalCompactReleaseReturn C x h p).toReal) w}

theorem renewalCompactReleaseAgain_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(t:ℝ)(x:Spatial 1)(h:ℝ≥0):
    MeasurableSet (renewalCompactReleaseAgain C w t x h):=by
  let R:=renewalCompactReleaseReturn C x h
  have hR:=renewalCompactReleaseReturn_measurable hC x h
  change MeasurableSet ({p:SpatialPath 1|R p≠⊤}∩
    {p|renewalActualOpenAt (t+(h:ℝ)+(R p).toReal) w})
  have hM:Measurable (fun p:SpatialPath 1=>t+(h:ℝ)+(R p).toReal):=
    measurable_const.add (ENNReal.measurable_toReal.comp hR)
  exact (measurableSet_eq_fun hR (measurable_const:Measurable (fun _:SpatialPath 1=>(⊤:ℝ≥0∞)))).compl.inter
    ((hM.prodMk measurable_const) renewalActualOpenAt_joint_measurable)

theorem renewalCompactReleaseAgain_bound {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(w:RenewalPhase)(t:ℝ)
    (hOpen:renewalActualOpenAt t w){h:ℝ≥0}(hh:(h:ℝ)=renewalResidualOpen t w):
    (wienerMeasure 1) (renewalCompactReleaseAgain C w t x h)≤1/7:=by
  have hRes:=renewalResidualOpen_mem t w hOpen
  have hPos:0<h:=by exact_mod_cast (hh.symm ▸ hRes.1)
  have hLe:h≤1:=by exact_mod_cast (hh.symm ▸ hRes.2.le)
  have hSub:renewalCompactReleaseAgain C w t x h⊆
      {p|(25:ℝ≥0∞)≤renewalCompactReleaseReturn C x h p}:=by
    intro p hp
    change (25:ℝ≥0∞)≤renewalCompactReleaseReturn C x h p
    by_contra! hBad
    have hU:(renewalCompactReleaseReturn C x h p).toReal≤25:=by
      exact (ENNReal.toReal_mono ENNReal.ofNat_ne_top hBad.le)
    have hClosed:=renewal_closed_after_release w t hOpen ENNReal.toReal_nonneg hU
    exact hClosed (by simpa only [hh] using hp.2)
  have hTail:=renewalCompactRelease_return_tail25 hC hx hPos hLe
  exact ((measure_mono hSub).trans hTail.1).trans hTail.2.le


end Caloric.Actual
