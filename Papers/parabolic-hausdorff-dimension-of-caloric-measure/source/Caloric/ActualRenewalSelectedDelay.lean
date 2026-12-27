import Caloric.ActualRenewalListDelay
import Caloric.ActualRenewalWeightedFrame
import Caloric.ActualRenewalStoppedCountable

/-! Genuine conditional run-delay estimate AFTER a reached
decreasing-list history. First exit of a previous (shorter) list
is the actual launch of the next (longer) one; by the actual
weighted stopped full-frame theorem the future is fresh only
after this genuine causal path selection. Uses the verified
fixed-clock Lemma5 potential bound for the current list. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1100000

/-- Conversion from the true finite real elapsed duration to the
older accepted-clock hazard at physical scale λ_ℓ² = H². -/
theorem renewalHazardWeight_eq_finite_defect {H:ℝ}(hH:0<H)
    (u:ℝ≥0∞)(hu:u≠⊤):
    renewalHazardWeight (u.toReal/H^2)=ENNReal.ofReal (laplaceDefect H u):=by
  simp only [renewalHazardWeight,laplaceDefect,hu,if_false,neg_div]

/-- Real duration between successive finite nested list exits is
the actual restarted exit's duration, with the same original
Brownian path shifted at the earlier real stop. -/
theorem renewal_nested_exit_real_delay {n:ℕ}{D Ω:Set (SpaceTime n)}
    (hD:IsOpen D)(hΩ:IsOpen Ω)(hSub:D⊆Ω)(z:SpaceTime n)(p:SpatialPath n)
    (hT:exitTime .forward D z p≠⊤)(hU:exitTime .forward Ω z p≠⊤):
    let t:ℝ≥0:=(exitTime .forward D z p).toNNReal
    let d:=exitTime .forward Ω (trajectory .forward z p t) (spatialPathShift t p)
    d≠⊤∧(exitTime .forward Ω z p).toReal-(exitTime .forward D z p).toReal=d.toReal:=by
  intro t d
  have ht:(t:ℝ≥0∞)=exitTime .forward D z p:=ENNReal.coe_toNNReal hT
  have hle:(t:ℝ≥0∞)≤exitTime .forward Ω z p:=by
    rw [ht]
    exact exitTime_mono_domain hD hΩ hSub z p
  have he:exitTime .forward Ω z p=(t:ℝ≥0∞)+d:=
    exitTime_restart_eq hΩ z p t hle
  have hd:d≠⊤:=by
    intro h
    rw [h,add_top] at he
    exact hU he
  refine ⟨hd,?_⟩
  rw [he,ENNReal.toReal_add ENNReal.coe_ne_top hd,ht]
  ring

/-- Selection transfer on the genuine stopped full frame; arbitrary
nonnegative measurable test with a statewise bound at actual exit. -/
theorem renewal_selected_frame_cost_bound {D:Set (SpaceTime 1)}
    (hD:IsOpen D)(hDc:Dᶜ.Nonempty)
    {C:Set (Spatial 1)}(hC:IsClosed C)(hIn:∀z∉D,z.1∈C)
    {z:SpaceTime 1}(hz:z∈D){A:Set (SpatialPath 1)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast 1 s),MeasurableSet E∧
      A∩{p|exitTime .forward D z p≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E)
    (G:StopFrame 1→ℝ≥0∞)(hG:Measurable G)(B:ℝ≥0∞)
    (hForall:∀s:StopState 1,s.2∈C→(∫⁻p,G (s,p)∂wienerMeasure 1)≤B):
    let R:=(wienerMeasure 1).restrict (A∩finiteExitSet .forward D z)
    let t (p:SpatialPath 1):=(exitTime .forward D z p).toNNReal
    (∫⁻p,G (actualFrame z.1 p (t p))∂R)≤B*R univ:=by
  intro R t
  let P:=wienerMeasure 1
  let V (p:SpatialPath 1):=actualState z.1 p (t p)
  let F (p:SpatialPath 1):=actualFrame z.1 p (t p)
  let S:=Measure.map V R
  have ht:Measurable t:=exitNNReal_measurable hD z
  have hV:Measurable V:=(actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk ht)
  have hF:Measurable F:=(actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk ht)
  have hLaw:Measure.map F R=S.prod P:=renewal_stopped_frame_past_event
    (wienerLaw_actual 1) hD hDc hz z.1 hA hPast
  have hSupp:∀ᵐs∂S,s.2∈C:=by
    change ∀ᵐs∂Measure.map V R,s.2∈C
    have hSC:MeasurableSet {s:StopState 1|s.2∈C}:=measurable_snd hC.measurableSet
    apply (ae_map_iff hV.aemeasurable hSC).2
    filter_upwards [ae_restrict_mem (hA.inter (finiteExitSet_measurable hD z))] with p hp
    have hFin:exitTime .forward D z p≠⊤:=hp.2
    have hHit:trajectory .forward z p (t p)∉D:=(exitTime_isLeast hD hFin).1
    have hPos := hIn (trajectory .forward z p (t p)) hHit
    change physicalPos z.1 (t p) p∈C at hPos
    change physicalPos z.1 (t p) p∈C
    exact hPos
  change (∫⁻p,G (F p)∂R)≤B*R univ
  calc
    _=∫⁻v,G v∂Measure.map F R:=(lintegral_map hG hF).symm
    _=∫⁻s,∫⁻p,G (s,p)∂P ∂S:=by rw [hLaw,lintegral_prod _ hG.aemeasurable]
    _≤∫⁻_s,B ∂S:=lintegral_mono_ae (hSupp.mono hForall)
    _=B*R univ:=by
      rw [lintegral_const,show S univ=R univ from by
        change Measure.map V R univ=R univ;rw [Measure.map_apply hV MeasurableSet.univ,preimage_univ]]

/-- Position/time frame equality by actual definitions, separately
from the measure transport. -/
theorem renewal_selected_frame_state_eq (z:SpaceTime 1)(p:SpatialPath 1)(t:ℝ≥0):
    ((actualFrame z.1 p t).1.2,timeMake (timeValue z.2+((actualFrame z.1 p t).1.1:ℝ)))=
      trajectory .forward z p t:=by
  rfl

def renewalFramePhysicalState (z:SpaceTime 1)(s:StopState 1):SpaceTime 1:=
  (s.2,timeMake (timeValue z.2+(s.1:ℝ)))

def renewalFrameDefect (Ω:Set (SpaceTime 1))(H:ℝ)(z:SpaceTime 1)(v:StopFrame 1):ℝ≥0∞:=
  ENNReal.ofReal (laplaceDefect H (exitTime .forward Ω (renewalFramePhysicalState z v.1) v.2))

theorem renewalFramePhysicalState_measurable (z:SpaceTime 1):
    Measurable (renewalFramePhysicalState z):=
  measurable_snd.prodMk (continuous_timeMake.measurable.comp
    (measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_fst)))

theorem renewalFrameDefect_measurable {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(H:ℝ)(z:SpaceTime 1):
    Measurable (renewalFrameDefect Ω H z):=by
  let Q:StopFrame 1→SpaceTime 1×SpatialPath 1:=fun v=>(renewalFramePhysicalState z v.1,v.2)
  have hQ:Measurable Q:=((renewalFramePhysicalState_measurable z).comp measurable_fst).prodMk measurable_snd
  have hExit:Measurable (fun v:SpaceTime 1×SpatialPath 1=>exitTime .forward Ω v.1 v.2):=
    actual_exitTime_joint_measurable (c:=.forward) hΩ
  let L:ℝ≥0∞→ℝ≥0∞:=fun x=>ENNReal.ofReal (laplaceDefect H x)
  have hL:Measurable L:=ENNReal.measurable_ofReal.comp (laplaceDefect_measurable H)
  let J:SpaceTime 1×SpatialPath 1→ℝ≥0∞:=fun v=>exitTime .forward Ω v.1 v.2
  have hJ:Measurable J:=hExit
  change Measurable (L∘J∘Q)
  exact hL.comp (hJ.comp hQ)

theorem renewalFrameDefect_integral {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(H:ℝ)(z:SpaceTime 1)(s:StopState 1):
    (∫⁻p,renewalFrameDefect Ω H z (s,p)∂wienerMeasure 1)=
      ENNReal.ofReal (actualExpectedDefect .forward Ω H (renewalFramePhysicalState z s)):=by
  unfold renewalFrameDefect actualExpectedDefect
  have hI:=ofReal_integral_eq_lintegral_ofReal
    (actualDefect_integrable (c:=.forward) hΩ H (renewalFramePhysicalState z s))
    (ae_of_all _ (fun p=>laplaceDefect_nonneg H (exitTime .forward Ω (renewalFramePhysicalState z s) p)))
  exact hI.symm

theorem renewalFrameDefect_at_frame (Ω:Set (SpaceTime 1))(H:ℝ)(z:SpaceTime 1)
    (p:SpatialPath 1)(t:ℝ≥0):
    renewalFrameDefect Ω H z (actualFrame z.1 p t)=
      ENNReal.ofReal (laplaceDefect H (exitTime .forward Ω (trajectory .forward z p t) (spatialPathShift t p))):=by
  unfold renewalFrameDefect renewalFramePhysicalState
  rw [renewal_selected_frame_state_eq]
  rfl

/-- Generic actual finite selected delay, measured on a selected
original Wiener trajectory. -/
theorem renewal_selected_actual_delay_bound {D Ω:Set (SpaceTime 1)}
    (hD:IsOpen D)(hDc:Dᶜ.Nonempty)(hΩ:IsOpen Ω)(hSub:D⊆Ω)
    {C:Set (Spatial 1)}(hC:IsClosed C)(hIn:∀z∉D,z.1∈C)
    {z:SpaceTime 1}(hz:z∈D){A:Set (SpatialPath 1)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast 1 s),MeasurableSet E∧
      A∩{p|exitTime .forward D z p≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E)
    (H B:ℝ)(hB:0≤B)
    (hUniform:∀y:SpaceTime 1,y.1∈C→actualExpectedDefect .forward Ω H y≤B):
    let P:=wienerMeasure 1
    let R:=P.restrict (A∩finiteExitSet .forward D z)
    let t (p:SpatialPath 1):=(exitTime .forward D z p).toNNReal
    (∫⁻p,ENNReal.ofReal (laplaceDefect H
      (exitTime .forward Ω (trajectory .forward z p (t p)) (spatialPathShift (t p) p)))∂R)≤
        ENNReal.ofReal B * R univ:=by
  intro P R t
  have hForall:∀s:StopState 1,s.2∈C→(∫⁻p,renewalFrameDefect Ω H z (s,p)∂wienerMeasure 1)≤ENNReal.ofReal B:=by
    intro s hs
    rw [renewalFrameDefect_integral hΩ H z s]
    exact ENNReal.ofReal_le_ofReal (hUniform (renewalFramePhysicalState z s) hs)
  have hCost:=renewal_selected_frame_cost_bound hD hDc hC hIn hz hA hPast
    (renewalFrameDefect Ω H z) (renewalFrameDefect_measurable hΩ H z) _ hForall
  change (∫⁻p,renewalFrameDefect Ω H z (actualFrame z.1 p (t p))∂R)≤_ at hCost
  simp_rw [renewalFrameDefect_at_frame] at hCost
  exact hCost

/-- Literal current-list Lemma5 delay, integrated over a selected
finite previous contact. The factor is 65536√a/H in real physical
units, where a is the oldest tested window length. -/
theorem renewal_selected_list_delay {K N:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (w:RenewalInfiniteFamily){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    {D:Set (SpaceTime 1)}(hD:IsOpen D)(hDc:Dᶜ.Nonempty)
    (hSub:D⊆renewalListDomain (2*K) a w C N)(hIn:∀z∉D,z.1∈C)
    {z:SpaceTime 1}(hz:z∈D){A:Set (SpatialPath 1)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast 1 s),MeasurableSet E∧
      A∩{p|exitTime .forward D z p≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E)
    {H:ℝ}(hH:0<H):
    let P:=wienerMeasure 1
    let R:=P.restrict (A∩finiteExitSet .forward D z)
    let t (p:SpatialPath 1):=(exitTime .forward D z p).toNNReal
    (∫⁻p,ENNReal.ofReal (laplaceDefect H
      (exitTime .forward (renewalListDomain (2*K) a w C N)
        (trajectory .forward z p (t p)) (spatialPathShift (t p) p)))∂R)≤
        ENNReal.ofReal (65536*√(a:ℝ)/H) * R univ:=by
  exact renewal_selected_actual_delay_bound hD hDc
    (renewalListDomain_open (2*K) a w hC.isClosed N) hSub hC.isClosed hIn
    hz hA hPast H _ (by positivity)
    (fun y hy=>renewalList_actual_delay hK ha w hC hCn hy hH)

/-- Same actual conditional bound for the physical elapsed time
hazard in Lemma9. The real difference of nested first-hit times is
used only on the true finite current and previous hit events;
actual joint finiteness is supplied by the earlier Lemma5 theorem.
No infinity-to-zero identification is used on a non-null carrier. -/
theorem renewal_selected_list_real_hazard {K N:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (w:RenewalInfiniteFamily){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    {D:Set (SpaceTime 1)}(hD:IsOpen D)(hDc:Dᶜ.Nonempty)
    (hSub:D⊆renewalListDomain (2*K) a w C N)(hIn:∀z∉D,z.1∈C)
    {z:SpaceTime 1}(hz:z∈D){A:Set (SpatialPath 1)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast 1 s),MeasurableSet E∧
      A∩{p|exitTime .forward D z p≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E)
    {H:ℝ}(hH:0<H):
    let P:=wienerMeasure 1
    let R:=P.restrict (A∩finiteExitSet .forward D z)
    let Ω:=renewalListDomain (2*K) a w C N
    (∫⁻p,renewalHazardWeight
      (((exitTime .forward Ω z p).toReal-(exitTime .forward D z p).toReal)/H^2)∂R)≤
        ENNReal.ofReal (65536*√(a:ℝ)/H) * R univ:=by
  intro P R Ω
  let t (p:SpatialPath 1):=(exitTime .forward D z p).toNNReal
  have hPastFin:∀ᵐp∂R,exitTime .forward D z p≠⊤:=
    (ae_restrict_mem (hA.inter (finiteExitSet_measurable hD z))).mono (fun _ h=>h.2)
  have hCurrFin:∀ᵐp∂R,exitTime .forward Ω z p≠⊤:=
    ae_restrict_of_ae (renewalList_actual_finite hK ha w hC hCn z)
  have hEq:(fun p=>renewalHazardWeight
      (((exitTime .forward Ω z p).toReal-(exitTime .forward D z p).toReal)/H^2))=ᵐ[R]
      (fun p=>ENNReal.ofReal (laplaceDefect H
        (exitTime .forward Ω (trajectory .forward z p (t p)) (spatialPathShift (t p) p)))):=by
    filter_upwards [hPastFin,hCurrFin] with p h1 h2
    have h:=renewal_nested_exit_real_delay hD
      (renewalListDomain_open (2*K) a w hC.isClosed N) hSub z p h1 h2
    rw [h.2,renewalHazardWeight_eq_finite_defect hH _ h.1]
  rw [lintegral_congr_ae hEq]
  exact renewal_selected_list_delay hK ha w hC hCn hD hDc hSub hIn hz hA hPast hH

end Caloric.Actual
