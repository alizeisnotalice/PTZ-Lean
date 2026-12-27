import Caloric.ActualRenewalReleaseFrame

/-! Pathwise actual run decomposition for the source FIRST run
(testing the newest level alone). The absorbing target is literal:
space in C and newest clock closed. No hit can occur before the
current open window closes. From closure the first static C hit is
earlier than or equal to the next admissible hit. At that actual
contact either the newest clock is closed (the run ends) or open
(the true next release). Exact restart identities for actual exits
give the one-step discount inequality on the original trajectory,
including infinite paths without fake zero-time patching.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

def renewalAcceptedDomain (C:Set (Spatial 1))(w:RenewalPhase):Set (SpaceTime 1):=
  {z|z.1∉C∨renewalActualOpenAt (timeValue z.2) w}

theorem renewalAcceptedDomain_open {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    IsOpen (renewalAcceptedDomain C w):=
  (hC.isOpen_compl.preimage continuous_fst).union
    ((clockOpenWindows_open 1 (renewalOnset w)).preimage (continuous_timeValue.comp continuous_snd))

def renewalStateST (s:RenewalReleaseState):SpaceTime 1:=(s.2,timeMake s.1)

theorem renewalStateST_measurable:Measurable renewalStateST:=
  measurable_snd.prodMk (continuous_timeMake.measurable.comp measurable_fst)

def renewalAcceptedRunTime (C:Set (Spatial 1))(w:RenewalPhase)
    (v:RenewalReleaseSample):ℝ≥0∞:=
  exitTime .forward (renewalAcceptedDomain C w) (renewalStateST v.1) v.2

theorem renewalAcceptedRunTime_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    Measurable (renewalAcceptedRunTime C w):=by
  let F:RenewalReleaseSample→SpaceTime 1×SpatialPath 1:=
    fun v=>(renewalStateST v.1,v.2)
  have hF:Measurable F:=(renewalStateST_measurable.comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun q:SpaceTime 1×SpatialPath 1=>exitTime .forward
    (renewalAcceptedDomain C w) q.1 q.2)∘F)
  exact (actual_exitTime_joint_measurable (renewalAcceptedDomain_open hC w)).comp hF

/-- The currently open actual window remains open strictly until
its exact physical closure residual. This includes initial time
u=0 and excludes closure itself. -/
theorem renewal_open_until_release (w:RenewalPhase)(t:ℝ)(hOpen:renewalActualOpenAt t w)
    {u:ℝ}(hu:0≤u)(hU:u<renewalResidualOpen t w):
    renewalActualOpenAt (t+u) w:=by
  let j:=palmCycle w.1 (w.2+t)
  have hAge:(renewalHistory t w).2=t-renewalOnset w j:=by
    change w.2+t-palmOnset w.1 j=t-(palmOnset w.1 j-w.2)
    ring
  have hO:0<(renewalHistory t w).2∧(renewalHistory t w).2<1:=
    (renewalActualOpenAt_age t w).mp hOpen
  rw [hAge] at hO
  unfold renewalResidualOpen at hU
  rw [hAge] at hU
  unfold renewalActualOpenAt clockOpenWindows
  apply Set.mem_iUnion.mpr
  exact ⟨j,by constructor <;> linarith [hO.1,hU]⟩

/-- Actual closure waiting does not pass any admissible contact. -/
theorem renewalAcceptedRun_wait_le {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{v:RenewalReleaseSample}(hv:v.1∈renewalReleaseLive C w):
    (renewalStateResidual w v.1:ℝ≥0∞)≤renewalAcceptedRunTime C w v:=by
  by_contra! h
  have hfin:renewalAcceptedRunTime C w v≠⊤:=ne_of_lt (h.trans_le le_top)
  let u:ℝ≥0:=(renewalAcceptedRunTime C w v).toNNReal
  have hu:(u:ℝ)<renewalResidualOpen v.1.1 w:=by
    rw [←renewalStateResidual_exact hv]
    have H:(u:ℝ≥0∞)<renewalStateResidual w v.1:=by
      rw [show (u:ℝ≥0∞)=renewalAcceptedRunTime C w v from ENNReal.coe_toNNReal hfin]
      exact h
    exact_mod_cast H
  have hHit:= (exitTime_isLeast (renewalAcceptedDomain_open hC w) hfin).1
  have hStill:=renewal_open_until_release w v.1.1 hv.2 (show 0≤(u:ℝ) from u.property) hu
  apply hHit
  right
  change renewalActualOpenAt (v.1.1+(u:ℝ)) w
  exact hStill

/-- Static spatial hit does not depend on the time coordinate of
the start: clock time is not part of static-contact geometry. -/
theorem renewalCompactReturnTime_change_time (C:Set (Spatial 1))(x:Spatial 1)
    (t u:ℝ)(p:SpatialPath 1):
    renewalCompactReturnTime C (x,timeMake t) p=
      renewalCompactReturnTime C (x,timeMake u) p:=by
  have he:hitTimes .forward (renewalCompactReturnDomain C) (x,timeMake t) p=
      hitTimes .forward (renewalCompactReturnDomain C) (x,timeMake u) p:=by
    ext s
    rfl
  unfold renewalCompactReturnTime exitTime
  rw [he]

/-- The actual accepted time splits at the exact closure residual,
and then at the first static C contact. The remainder is precisely
the accepted run started at the physical next state with the same
original path shifted by the whole elapsed leg. -/
theorem renewalAcceptedRun_split {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{v:RenewalReleaseSample}(hv:v.1∈renewalReleaseLive C w)
    (hfin:renewalStateStaticReturn C w v≠⊤):
    renewalAcceptedRunTime C w v=
      ((renewalStateResidual w v.1:ℝ≥0∞)+renewalStateStaticReturn C w v)+
      renewalAcceptedRunTime C w (renewalStateNext C w v,renewalStateFuture C w v):=by
  let Ω:=renewalAcceptedDomain C w
  let h:=renewalStateResidual w v.1
  let r:ℝ≥0:=(renewalStateStaticReturn C w v).toNNReal
  let z:=renewalStateST v.1
  let zg:=trajectory .forward z v.2 h
  let q:=spatialPathShift h v.2
  have hΩ:IsOpen Ω:=renewalAcceptedDomain_open hC w
  have hWait:(h:ℝ≥0∞)≤exitTime .forward Ω z v.2:=renewalAcceptedRun_wait_le hC hv
  have hSplit:=exitTime_restart_eq hΩ z v.2 h hWait
  have hStatic:renewalCompactReturnTime C zg q=renewalStateStaticReturn C w v:=by
    change renewalCompactReturnTime C
      (physicalPos v.1.2 h v.2,timeMake (v.1.1+(h:ℝ))) q=
      renewalCompactReturnTime C (physicalPos v.1.2 h v.2,timeMake 0) q
    exact renewalCompactReturnTime_change_time C _ _ _ _
  have hSub:renewalCompactReturnDomain C⊆Ω:=fun y hy=>Or.inl hy
  have hrWait:(r:ℝ≥0∞)≤exitTime .forward Ω zg q:=by
    rw [show (r:ℝ≥0∞)=renewalStateStaticReturn C w v from ENNReal.coe_toNNReal hfin,←hStatic]
    exact exitTime_mono_domain (renewalCompactReturnDomain_open hC) hΩ hSub zg q
  have hSplit':=exitTime_restart_eq hΩ zg q r hrWait
  have hEnd:trajectory .forward zg q r=renewalStateST (renewalStateNext C w v):=by
    apply Prod.ext
    · rfl
    · change timeMake (v.1.1+(h:ℝ)+(r:ℝ))=
        timeMake (v.1.1+(h:ℝ)+(renewalStateStaticReturn C w v).toReal)
      rfl
  have hFuture:spatialPathShift r q=renewalStateFuture C w v:=rfl
  change exitTime .forward Ω z v.2=((h:ℝ≥0∞)+renewalStateStaticReturn C w v)+
        exitTime .forward Ω (renewalStateST (renewalStateNext C w v)) (renewalStateFuture C w v)
  rw [hSplit,hSplit',hEnd,hFuture,
      show (r:ℝ≥0∞)=renewalStateStaticReturn C w v from ENNReal.coe_toNNReal hfin,add_assoc]

theorem renewalAcceptedRun_zero_if_closed {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{v:RenewalReleaseSample}
    (hx:v.1.2∈C)(hClosed:¬renewalActualOpenAt v.1.1 w)(hp:v.2 0=0):
    renewalAcceptedRunTime C w v=0:=by
  apply renewal_exitTime_zero_of_outside (renewalAcceptedDomain_open hC w) _ v.2 hp
  change ¬(v.1.2∉C∨renewalActualOpenAt v.1.1 w)
  exact fun h=>h.elim (fun hn=>hn hx) hClosed

/-- The actual future after any static-return split starts at zero,
even on paths patched at a nonfinite return. Only finite successful
contacts use its physical position/time. -/
theorem renewalStateFuture_zero (C:Set (Spatial 1))(w:RenewalPhase)(v:RenewalReleaseSample):
    renewalStateFuture C w v 0=0:=by
  simp [renewalStateFuture,spatialPathShift]

/-- Pointwise one-step discount inequality on the actual same
trajectory. At infinite static return the first leg's defect is
already one; at a closed finite contact the remaining defect is
zero; at a newly open finite contact the actual continuation is
exactly the selected-release future. -/
theorem renewalAcceptedRun_discount_split {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{v:RenewalReleaseSample}(hv:v.1∈renewalReleaseLive C w)(H:ℝ):
    laplaceDefect H (renewalAcceptedRunTime C w v)≤
      laplaceDefect H ((renewalStateResidual w v.1:ℝ≥0∞)+renewalStateStaticReturn C w v)+
      (renewalStateContinue C w).indicator
        (fun v=>laplaceDefect H
          (renewalAcceptedRunTime C w (renewalStateFutureFrame C w v))) v:=by
  classical
  by_cases hfin:renewalStateStaticReturn C w v=⊤
  · rw [hfin,add_top]
    have hTop:laplaceDefect H ⊤=1:=by simp [laplaceDefect]
    rw [hTop]
    exact (laplaceDefect_le_one _ _).trans
      (le_add_of_nonneg_right (Set.indicator_nonneg (fun v _=>laplaceDefect_nonneg _ _) _))
  · have hSplit:=renewalAcceptedRun_split hC hv hfin
    rw [hSplit]
    refine (laplaceDefect_subadd H _ _).trans (add_le_add (le_refl _) ?_)
    by_cases hOpen:renewalActualOpenAt (renewalStateNext C w v).1 w
    · have hC':v∈renewalStateContinue C w:=⟨hv,hfin,hOpen⟩
      rw [indicator_of_mem hC']
      rfl
    · have hNC:v∉renewalStateContinue C w:=fun h=>hOpen h.2.2
      have hx:(renewalStateNext C w v).2∈C:=renewalCompactReturnTime_at_C hC _ _ hfin
      have hZero:=renewalAcceptedRun_zero_if_closed hC
        (v:=(renewalStateNext C w v,renewalStateFuture C w v)) hx hOpen (renewalStateFuture_zero C w v)
      rw [hZero,laplaceDefect_zero,indicator_of_notMem hNC]

end Caloric.Actual
