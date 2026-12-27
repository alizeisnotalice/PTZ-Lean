import Caloric.ActualRenewalFirstRun
import Caloric.ActualAnchorScale

/-! Exact physical scaling of the original single-newest-level
accepted first hit. Brownian time is divided by the actual window
length a, locations by sqrt(a), with the genuine Wiener path
scaling law. The actual normalized first-run discount estimate
therefore gives 3 sqrt(a)/H /27 at older scale H². No additional
abstract probability or scaling of a proxy hitting time. Source-only.
-/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

def renewalPhysicalAcceptedDomain (a:ℝ≥0)(C:Set (Spatial 1))(w:RenewalPhase):
    Set (SpaceTime 1):=
  {z|z.1∉C∨renewalActualOpenAt (timeValue z.2/(a:ℝ)) w}

theorem renewalPhysicalAcceptedDomain_open (a:ℝ≥0){C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    IsOpen (renewalPhysicalAcceptedDomain a C w):=
  (hC.isOpen_compl.preimage continuous_fst).union
    ((clockOpenWindows_open 1 (renewalOnset w)).preimage
      ((continuous_timeValue.comp continuous_snd).div_const _))

def renewalPhysicalAcceptedTime (a:ℝ≥0)(C:Set (Spatial 1))(w:RenewalPhase)
    (v:RenewalReleaseSample):ℝ≥0∞:=
  exitTime .forward (renewalPhysicalAcceptedDomain a C w) (renewalStateST v.1) v.2

def renewalNormalizedCarrier (a:ℝ≥0)(C:Set (Spatial 1)):Set (Spatial 1):=
  (fun x:Spatial 1=>√(a:ℝ)•x) ⁻¹' C

theorem renewalNormalizedCarrier_closed (a:ℝ≥0){C:Set (Spatial 1)}(hC:IsClosed C):
    IsClosed (renewalNormalizedCarrier a C):=
  by
  have h:Continuous (fun x:Spatial 1=>√(a:ℝ)•x):=continuous_id.const_smul (√(a:ℝ))
  exact hC.preimage h

def renewalNormalizedState (a:ℝ≥0)(s:RenewalReleaseState):RenewalReleaseState:=
  (s.1/(a:ℝ),(√(a:ℝ))⁻¹•s.2)

theorem renewalNormalizedState_measurable (a:ℝ≥0):Measurable (renewalNormalizedState a):=
  by
  have h:Measurable (fun s:RenewalReleaseState=>(√(a:ℝ))⁻¹•s.2):=
    (continuous_snd.const_smul ((√(a:ℝ))⁻¹)).measurable
  exact (measurable_fst.div_const _).prodMk h

theorem renewalNormalizedState_mem {a:ℝ≥0}(ha:0<a){C:Set (Spatial 1)}
    {s:RenewalReleaseState}(hs:s.2∈C):
    (renewalNormalizedState a s).2∈renewalNormalizedCarrier a C:=by
  change √(a:ℝ)•((√(a:ℝ))⁻¹•s.2)∈C
  have haR:0<(a:ℝ):=ha
  have hSqrt:√(a:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 haR)
  rw [smul_smul,mul_inv_cancel₀ hSqrt,one_smul]
  exact hs

/-- Actual matching of the physical trajectory and the scaled
normalized trajectory at all nonnegative continuous times. -/
theorem renewal_scaled_hit_iff {a:ℝ≥0}(ha:0<a)(C:Set (Spatial 1))(w:RenewalPhase)
    (s:RenewalReleaseState)(p:SpatialPath 1)(t:ℝ≥0):
    trajectory .forward (renewalStateST s) p (a*t)∉renewalPhysicalAcceptedDomain a C w↔
      trajectory .forward (renewalStateST (renewalNormalizedState a s))
        (spatialPathScale a p) t∉renewalAcceptedDomain (renewalNormalizedCarrier a C) w:=by
  have haR:0<(a:ℝ):=ha
  have hSqrt:√(a:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 haR)
  have hs:√(a:ℝ)•(trajectory .forward (renewalStateST (renewalNormalizedState a s))
    (spatialPathScale a p) t).1=(trajectory .forward (renewalStateST s) p (a*t)).1:=by
    change √(a:ℝ)•((√(a:ℝ))⁻¹•s.2+√(2:ℝ)•((√(a:ℝ))⁻¹•p (a*t)))=
      s.2+√(2:ℝ)•p (a*t)
    rw [smul_add,smul_smul,mul_inv_cancel₀ hSqrt,one_smul]
    congr 1
    simp only [smul_smul]
    congr 1
    field_simp [hSqrt]
  have ht:timeValue (trajectory .forward (renewalStateST s) p (a*t)).2/(a:ℝ)=
      timeValue (trajectory .forward (renewalStateST (renewalNormalizedState a s))
        (spatialPathScale a p) t).2:=by
    change (s.1+(a*t:ℝ≥0))/(a:ℝ)=s.1/(a:ℝ)+(t:ℝ)
    rw [NNReal.coe_mul]
    field_simp [haR.ne'] <;> ring
  change ¬((trajectory .forward (renewalStateST s) p (a*t)).1∉C∨
    renewalActualOpenAt (timeValue (trajectory .forward (renewalStateST s) p (a*t)).2/(a:ℝ)) w)↔
    ¬(√(a:ℝ)•(trajectory .forward (renewalStateST (renewalNormalizedState a s))
      (spatialPathScale a p) t).1∉C∨renewalActualOpenAt
        (timeValue (trajectory .forward (renewalStateST (renewalNormalizedState a s))
          (spatialPathScale a p) t).2) w)
  rw [hs,ht]

/-- Exact sublevel equivalence for all finite radii. Multiplying
actual normalized exit time by a is therefore precisely the
physical exit time, even if either is infinite. -/
theorem renewalPhysicalAccepted_sublevel {a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)(v:RenewalReleaseSample)(t:ℝ≥0):
    renewalPhysicalAcceptedTime a C w v≤(a*t:ℝ≥0)↔
      renewalAcceptedRunTime (renewalNormalizedCarrier a C) w
        (renewalNormalizedState a v.1,spatialPathScale a v.2)≤t:=by
  let Z:=renewalStateST v.1
  let Y:=renewalStateST (renewalNormalizedState a v.1)
  let Ω:=renewalPhysicalAcceptedDomain a C w
  let D:=renewalAcceptedDomain (renewalNormalizedCarrier a C) w
  have hΩ:=renewalPhysicalAcceptedDomain_open a hC w
  have hD:=renewalAcceptedDomain_open (renewalNormalizedCarrier_closed a hC) w
  change exitTime .forward Ω Z v.2≤(a*t:ℝ≥0)↔
    exitTime .forward D Y (spatialPathScale a v.2)≤t
  rw [exitTime_le_iff_hit hΩ,exitTime_le_iff_hit hD]
  constructor
  · rintro ⟨u,hu,hHit⟩
    let q:=u/a
    have he:a*q=u:=by
      unfold q
      rw [mul_comm,div_mul_cancel₀ _ ha.ne']
    have hq:q≤t:=by
      apply (div_le_iff₀ ha).2
      simpa [mul_comm] using hu
    refine ⟨q,hq,?_⟩
    change trajectory .forward Y (spatialPathScale a v.2) q∉D
    apply (renewal_scaled_hit_iff ha C w v.1 v.2 q).mp
    rw [he]
    exact hHit
  · rintro ⟨u,hu,hHit⟩
    refine ⟨a*u,mul_le_mul_right hu _,?_⟩
    exact (renewal_scaled_hit_iff ha C w v.1 v.2 u).mpr hHit

theorem renewalPhysicalAcceptedTime_scale {a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)(v:RenewalReleaseSample):
    renewalPhysicalAcceptedTime a C w v=(a:ℝ≥0∞)*
      renewalAcceptedRunTime (renewalNormalizedCarrier a C) w
        (renewalNormalizedState a v.1,spatialPathScale a v.2):=by
  let A:=renewalPhysicalAcceptedTime a C w v
  let D:=renewalAcceptedRunTime (renewalNormalizedCarrier a C) w
        (renewalNormalizedState a v.1,spatialPathScale a v.2)
  have hs:∀t:ℝ≥0,A≤(a*t:ℝ≥0)↔D≤t:=
    renewalPhysicalAccepted_sublevel ha hC w v
  change A=(a:ℝ≥0∞)*D
  apply le_antisymm
  · by_cases hD:D=⊤
    · rw [hD,ENNReal.mul_top (by exact_mod_cast ha.ne')]
      exact le_top
    · have hd:(D.toNNReal:ℝ≥0∞)=D:=ENNReal.coe_toNNReal hD
      have h: A≤(a*D.toNNReal:ℝ≥0):=(hs D.toNNReal).mpr (by rw [hd])
      simpa only [ENNReal.coe_mul,hd] using h
  · by_cases hA:A=⊤
    · rw [hA]
      exact le_top
    · let t:=A.toNNReal/a
      have he:a*t=A.toNNReal:=by unfold t;rw [mul_comm,div_mul_cancel₀ _ ha.ne']
      have hA':(a*t:ℝ≥0∞)=A:=by
        rw [←ENNReal.coe_mul,he,ENNReal.coe_toNNReal hA]
      have hD:D≤t:=(hs t).mp (by rw [show ((a*t:ℝ≥0):ℝ≥0∞)=A from by rw [he,ENNReal.coe_toNNReal hA]])
      exact (mul_le_mul_right hD (a:ℝ≥0∞)).trans_eq hA'

/-- Exact Laplace transform under the actual physical time scale.
Set v=sqrt(a)/H, so normalized rate v² is exactly a/H². -/
theorem renewal_scaled_defect {a:ℝ≥0}(ha:0<a){H:ℝ}(hH:0<H)(u:ℝ≥0∞):
    laplaceDefect H ((a:ℝ≥0∞)*u)=laplaceDefect (1/(√(a:ℝ)/H)) u:=by
  have ha':(a:ℝ≥0∞)≠0:=by exact_mod_cast ha.ne'
  by_cases hu:u=⊤
  · rw [hu,ENNReal.mul_top ha']
    rfl
  · have hfin:(a:ℝ≥0∞)*u≠⊤:=ENNReal.mul_ne_top ENNReal.coe_ne_top hu
    simp only [laplaceDefect,hfin,hu,if_false,ENNReal.toReal_mul,ENNReal.coe_toReal]
    congr 2
    have haR:0<(a:ℝ):=ha
    have hs:√(a:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 haR)
    field_simp [hH.ne',hs] <;> rw [Real.sq_sqrt (show (0:ℝ)≤(a:ℝ) from a.coe_nonneg)] <;> ring


/-- Literal normalized single incoming state, extracted from the
true finite arbitrary input law with a Dirac at that state. -/
theorem renewalActualFirstRun_normalized_fixed_state {C:Set (Spatial 1)}(hC:IsClosed C)
    (s:RenewalReleaseState)(hs:s.2∈C){v:ℝ}(hv:0<v)(hv1:v≤1):
    (∫⁻w,∫⁻p,ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C w (s,p)))
        ∂wienerMeasure 1 ∂renewalClockMeasure)≤ENNReal.ofReal (3*v)/27:=by
  let μ:=Measure.dirac s
  let P:=wienerMeasure 1
  let G (z:RenewalPhase×RenewalReleaseSample):ℝ≥0∞:=
    ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C z.1 z.2))
  have hG:Measurable G:=ENNReal.measurable_ofReal.comp
    ((laplaceDefect_measurable _).comp (renewalAcceptedRunTime_joint_measurable hC))
  have hSupp:∀ᵐs'∂μ,s'.2∈C:=by
    exact (ae_dirac_iff (measurable_snd hC.measurableSet)).2 hs
  have h:=renewalActualFirstRun_discount hC μ hSupp hv hv1
  change (∫⁻z,G z∂renewalClockMeasure.prod (μ.prod P))≤ENNReal.ofReal (3*v)*μ univ/27 at h
  rw [lintegral_prod _ hG.aemeasurable] at h
  have he:∀w,(∫⁻z,G (w,z)∂μ.prod P)=∫⁻p,G (w,s,p)∂P:=by
    intro w
    have hM:Measurable (fun z:RenewalReleaseSample=>G (w,z)):=
      hG.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hM.aemeasurable]
    exact lintegral_dirac s _
  simp_rw [he] at h
  simpa [G,μ,P] using h

/-- Literal original physical first-run discount at an independent
newest clock and one fixed incoming state, with arbitrary real
absolute time and arbitrary closed contact set. The exact factor
is 3 sqrt(a)/H /27. This covers source first edge for every
external incoming time/location, including singular conditional
sampling independent of the newest clock. -/
theorem renewalPhysicalFirstRun_fixed_state {a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(s:RenewalReleaseState)(hs:s.2∈C)
    {H:ℝ}(hH:0<H)(hRatio:√(a:ℝ)/H≤1):
    (∫⁻w,∫⁻p,ENNReal.ofReal (laplaceDefect H (renewalPhysicalAcceptedTime a C w (s,p)))
      ∂wienerMeasure 1 ∂renewalClockMeasure)≤
      ENNReal.ofReal (3*√(a:ℝ)/H)/27:=by
  let P:=wienerMeasure 1
  let C':=renewalNormalizedCarrier a C
  let s':=renewalNormalizedState a s
  let v:=√(a:ℝ)/H
  have hv:0<v:=div_pos (Real.sqrt_pos.2 ha) hH
  have hNorm:=renewalActualFirstRun_normalized_fixed_state (renewalNormalizedCarrier_closed a hC) s'
    (renewalNormalizedState_mem ha hs) hv hRatio
  have hLaw:Measure.map (spatialPathScale a) P=P:=actual_wiener_scale (wienerLaw_actual 1) ha.ne'
  have he:∀w,(∫⁻p,ENNReal.ofReal (laplaceDefect H (renewalPhysicalAcceptedTime a C w (s,p)))∂P)=
      ∫⁻q,ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C' w (s',q)))∂P:=by
    intro w
    let G:SpatialPath 1→ℝ≥0∞:=fun q=>ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C' w (s',q)))
    have hG:Measurable G:=ENNReal.measurable_ofReal.comp
      ((laplaceDefect_measurable _).comp ((renewalAcceptedRunTime_measurable
        (renewalNormalizedCarrier_closed a hC) w).comp (measurable_const.prodMk measurable_id)))
    calc
      _=∫⁻p,G (spatialPathScale a p)∂P:=by
        apply lintegral_congr
        intro p
        rw [renewalPhysicalAcceptedTime_scale ha hC w (s,p),renewal_scaled_defect ha hH]
      _=∫⁻q,G q∂P:=by rw [←lintegral_map hG (spatialPathScale_measurable a),hLaw]
      _=_:=rfl
  change (∫⁻w,∫⁻p,ENNReal.ofReal (laplaceDefect H (renewalPhysicalAcceptedTime a C w (s,p)))∂P∂renewalClockMeasure)≤_
  rw [show (fun w:RenewalPhase=>∫⁻p,ENNReal.ofReal (laplaceDefect H (renewalPhysicalAcceptedTime a C w (s,p)))∂P)=(fun w=>∫⁻q,ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C' w (s',q)))∂P) from funext he]
  have hEq:3*v=3*√(a:ℝ)/H:=by unfold v;ring
  exact hNorm.trans_eq (by rw [hEq])

end Caloric.Actual
