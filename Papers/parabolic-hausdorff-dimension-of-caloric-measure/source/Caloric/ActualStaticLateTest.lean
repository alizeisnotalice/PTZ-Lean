import Caloric.ActualStaticPhaseLaw
import Caloric.ActualRenewalAcceptedRun

/-! True late static-contact test bound for all nonnegative Borel
tests supported beyond R>0, using deterministic Brownian survival
and an actual free point-return tail. A modest constant 8√2/√π
suffices for the manuscript's steady release bound of two. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory ProbabilityTheory Function Metric
set_option maxHeartbeats 1200000

def staticLateContactTest (C:Set (Spatial 1))(z:Spatial 1)(g:ℝ→ℝ≥0∞)(p:SpatialPath 1):ℝ≥0∞:=
  let T:=renewalCompactReturnTime C (z,timeMake 0) p
  if T≠⊤ then g T.toReal else 0

lemma staticLateContactTest_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(z:Spatial 1)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g):Measurable (staticLateContactTest C z g):=by
  have hT:=exitTime_measurable (c:=.forward) (renewalCompactReturnDomain_open hC) (z,timeMake 0)
  exact Measurable.ite (measurableSet_eq_fun hT measurable_const).compl
    (hg.comp (ENNReal.measurable_toReal.comp hT)) measurable_const

lemma staticLateContactTest_eq_group {C:Set (Spatial 1)}(hC:IsClosed C)
    (z:Spatial 1)(g:ℝ→ℝ≥0∞)(p:SpatialPath 1):
    staticLateContactTest C z g p=staticGroupTest C C z g p:=by
  classical
  unfold staticLateContactTest staticGroupTest
  by_cases hf:renewalCompactReturnTime C (z,timeMake 0) p≠⊤
  · have hX:staticContactPoint C z p∈C:=renewalCompactReturnTime_at_C hC _ _ hf
    simp [hf,hX]
  · simp [hf]

/-- Put the deterministic restart at R/2. All actual late times
have survived it, hence the exact shifted future law applies. -/
lemma actual_staticLateContact_split {C:Set (Spatial 1)}(hC:IsClosed C)(z:Spatial 1)
    {u:ℝ≥0}(hu:0<u){g:ℝ→ℝ≥0∞}(hg0:∀r:ℝ,r≤(u:ℝ)→g r=0)(p:SpatialPath 1):
    staticLateContactTest C z g p=
      {p:SpatialPath 1|(u:ℝ≥0∞)<renewalCompactReturnTime C (z,timeMake 0) p}.indicator
        (fun p=>staticGroupTest C C (physicalPos z u p) (fun r=>g ((u:ℝ)+r)) (spatialPathShift u p)) p:=by
  classical
  let T:=renewalCompactReturnTime C (z,timeMake 0) p
  let X:=physicalPos z u p
  let Q:=spatialPathShift u p
  by_cases hT:(u:ℝ≥0∞)<T
  · have he:T=(u:ℝ≥0∞)+renewalCompactReturnTime C (X,timeMake 0) Q:=by
      have h:=exitTime_restart_eq (renewalCompactReturnDomain_open hC) (z,timeMake 0) p u hT.le
      change T=(u:ℝ≥0∞)+renewalCompactReturnTime C (trajectory .forward (z,timeMake 0) p u) Q at h
      rw [show trajectory .forward (z,timeMake 0) p u=(X,timeMake (0+(u:ℝ))) from rfl,
        renewalCompactReturnTime_change_time C X _ 0 Q] at h
      exact h
    rw [indicator_of_mem hT,←staticLateContactTest_eq_group hC]
    unfold staticLateContactTest
    change (if T≠⊤ then g T.toReal else 0)=_
    rw [he]
    by_cases hFin:renewalCompactReturnTime C (X,timeMake 0) Q≠⊤
    · rw [if_pos hFin,if_pos (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,hFin⟩),
        ENNReal.toReal_add ENNReal.coe_ne_top hFin,ENNReal.coe_toReal]
    · have hTop:renewalCompactReturnTime C (X,timeMake 0) Q=⊤:=not_not.mp hFin
      change (if (u:ℝ≥0∞)+renewalCompactReturnTime C (X,timeMake 0) Q≠⊤ then _ else 0)=
        if renewalCompactReturnTime C (X,timeMake 0) Q≠⊤ then _ else 0
      simp [hTop]
  · rw [indicator_of_notMem hT]
    have hU:T≤(u:ℝ≥0∞):=le_of_not_gt hT
    have hFin:T≠⊤:=ne_top_of_le_ne_top ENNReal.coe_ne_top hU
    unfold staticLateContactTest
    rw [if_pos hFin]
    exact hg0 _ (by exact ENNReal.toReal_mono ENNReal.coe_ne_top hU)

/-- Exact genuine late-time sublaw estimate: every Borel test
supported on [R,∞) is dominated by a constant times dt. We retain
the actual release point x∈C as an available reference for survival;
no nearest-point measurable selection is required. -/
theorem actual_static_late_test_bound {C:Set (Spatial 1)}(hC:IsCompact C)
    {x:Spatial 1}(hx:x∈C)(z:Spatial 1){R:ℝ≥0}(hR:0<R)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g)(hSupp:∀t,t<(R:ℝ)→g t=0):
    (∫⁻p,staticLateContactTest C z g p∂wienerMeasure 1)≤
      ENNReal.ofReal (16*|z 0-x 0| / ((R:ℝ)^(3/2:ℝ)))*(∫⁻t,g t):=by
  let P:=wienerMeasure 1
  let u:ℝ≥0:=R/2
  have hu:0<u:=by unfold u;positivity
  have hU:(u:ℝ)<(R:ℝ):=by exact_mod_cast (show u<R from by unfold u;exact half_lt_self hR)
  let Ω:=renewalCompactReturnDomain C
  let S:Set (SpatialPath 1):={p|(u:ℝ≥0∞)<renewalCompactReturnTime C (z,timeMake 0) p}
  let A:=(pastHitEvent .forward Ω (z,timeMake 0) u)ᶜ
  let M:=P.restrict S
  let frame(p:SpatialPath 1):=actualFrame z p u
  let state(p:SpatialPath 1):=actualState z p u
  let g' (r:ℝ):=g ((u:ℝ)+r)
  let G(v:Spatial 1×SpatialPath 1):=staticGroupTest C C v.1 g' v.2
  let J(w:StopFrame 1):Spatial 1×SpatialPath 1:=(w.1.2,w.2)
  let F:=G∘J
  let H(y:Spatial 1):=∫⁻p,G (y,p)∂P
  have hΩ:IsOpen Ω:=renewalCompactReturnDomain_open hC.isClosed
  have hΩne:Ωᶜ.Nonempty:=⟨(x,timeMake 0),by simpa [Ω,renewalCompactReturnDomain] using hx⟩
  have hA:MeasurableSet A:=(pastHitEvent_measurable .forward Ω (z,timeMake 0) u).compl
  have hS:MeasurableSet S:=measurableSet_lt measurable_const (exitTime_measurable (c:=.forward) hΩ _)
  have hState:Measurable state:=(actualState_joint_continuous z).measurable.comp (measurable_id.prodMk measurable_const)
  have hFrame:Measurable frame:=(actualFrame_joint_continuous z).measurable.comp (measurable_id.prodMk measurable_const)
  have hg':Measurable g':=hg.comp (measurable_const.add measurable_id)
  have hG:Measurable G:=staticGroupTest_joint_measurable hC.isClosed hC.isClosed.measurableSet hg'
  have hJ:Measurable J:=measurable_fst.snd.prodMk measurable_snd
  have hF:Measurable F:=hG.comp hJ
  have hH:Measurable H:=hG.lintegral_prod_right'
  have hMark:Measure.map frame M=(Measure.map state M).prod P:=by
    have he:S=coordPast u ⁻¹' A:=strictSurvival_past_set .forward hΩ hΩne (z,timeMake 0) u
    unfold M P;rw [he];exact deterministic_full_frame_law (wienerLaw_actual 1) z u hA
  let Y:=killedPositionLaw .forward Ω ((z,timeMake 0),u)
  have hOut:∀ᵐy∂Y,y∉C:=killed_position_outside_static_phase hC.isClosed hΩ 0 z u
    (fun y=>by simp [Ω,renewalCompactReturnDomain])
  have hMain:(∫⁻p,staticLateContactTest C z g p∂P)=∫⁻y,H y∂Y:=by
    simp_rw [actual_staticLateContact_split hC.isClosed z hu (fun r hr=>hSupp r (hr.trans_lt hU))]
    rw [lintegral_indicator hS]
    change (∫⁻p,F (frame p)∂M)=_
    rw [←lintegral_map hF hFrame,hMark,lintegral_prod _ hF.aemeasurable]
    change (∫⁻w,(H∘Prod.snd) w∂Measure.map state M)=_
    rw [lintegral_map (hH.comp measurable_snd) hState]
    unfold Y killedPositionLaw
    rw [lintegral_map hH (physicalPos_variable_measurable z measurable_const)]
    rfl
  have hTrans:(∫⁻r,g' r)=∫⁻t,g t:=by
    have hMP:=measurePreserving_add_left (volume:Measure ℝ) (u:ℝ)
    calc
      _=∫⁻t,g t∂Measure.map (fun r:ℝ=>(u:ℝ)+r) volume:=(lintegral_map hg hMP.measurable).symm
      _=_:=by rw [hMP.map_eq]
  have hDom:∀ᵐy∂Y,H y≤ENNReal.ofReal (4/(u:ℝ))*(∫⁻t,g t):=by
    filter_upwards [hOut] with y hy
    apply (actual_static_group_density_bound hC hC.isClosed.measurableSet hy hg').trans
    calc
      _≤∫⁻r,ENNReal.ofReal (4/(u:ℝ))*g' r:=by
        apply lintegral_mono;intro r
        change staticGroupEnvelope C y r*g' r≤ENNReal.ofReal (4/(u:ℝ))*g' r
        by_cases h:r<(u:ℝ)
        · have h0:g' r=0:=hSupp _ (by unfold u at *;push_cast at *;linarith)
          rw [h0,mul_zero,mul_zero]
        · have hr:0<r:=(show 0<(u:ℝ) from hu).trans_le (le_of_not_gt h)
          apply mul_le_mul_left;unfold staticGroupEnvelope;rw [if_pos hr]
          apply ENNReal.ofReal_le_ofReal
          have hE:exp (-(infDist y C)^2/(8*r))≤1:=exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          calc
            _≤(4/r)*1:=mul_le_mul_of_nonneg_left hE (by positivity)
            _=4/r:=mul_one _
            _≤4/(u:ℝ):=div_le_div_of_nonneg_left (by norm_num) (show 0<(u:ℝ) from hu) (le_of_not_gt h)
      _=_:=by rw [lintegral_const_mul _ hg',hTrans]
  have hMass:Y univ≤ENNReal.ofReal (|z 0-x 0| / (√π*√(u:ℝ))):=by
    unfold Y killedPositionLaw
    rw [Measure.map_apply (physicalPos_variable_measurable z measurable_const) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    exact (measure_mono (fun p hp=>(show (u:ℝ≥0∞)<renewalCompactReturnTime C (z,timeMake 0) p from hp).le)).trans
      (renewalCompactReturn_tail hC.isClosed hx (z,timeMake 0) hu)
  rw [hMain]
  apply (lintegral_mono_ae hDom).trans
  rw [lintegral_const]
  refine (mul_le_mul_right hMass _).trans ?_
  rw [mul_assoc,mul_comm (∫⁻t,g t),←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  -- R=2u, √π≥1, √2≤2; thus 4/u / (√π√u) ≤ 16/R^(3/2).
  have hRn:0<(R:ℝ):=hR
  have huR:(u:ℝ)=(R:ℝ)/2:=by unfold u;norm_num
  have hPow:(R:ℝ)^(3/2:ℝ)=(R:ℝ)*√(R:ℝ):=by rw [show (3/2:ℝ)=1+1/2 by ring,rpow_add hRn,rpow_one,←sqrt_eq_rpow]
  have hS:√(R:ℝ)≤2*√(u:ℝ):=by
    apply (sqrt_le_left (by positivity)).2
    rw [mul_pow,sq_sqrt (show 0≤(u:ℝ) from u.property),huR]
    nlinarith
  have hπ:1≤√π:=by nlinarith [sq_sqrt pi_pos.le,sqrt_nonneg π,Real.pi_gt_three]
  have hD:0<√π*√(u:ℝ):=by positivity
  rw [hPow]
  apply (le_div_iff₀ (by positivity)).2
  have hQ:0<(u:ℝ):=hu
  field_simp [ne_of_gt hQ,ne_of_gt (sqrt_pos.2 pi_pos),ne_of_gt (sqrt_pos.2 hQ)]
  have h1:=mul_le_mul_of_nonneg_left hS (show 0≤4*|z 0-x 0| *(R:ℝ) from by positivity)
  have h2:=mul_le_mul_of_nonneg_right hπ (show 0≤16*(u:ℝ)*|z 0-x 0| *√(u:ℝ) from by positivity)
  have hRu:(R:ℝ)=2*(u:ℝ):=by linarith
  rw [hRu] at h1 ⊢
  nlinarith

end Caloric.Actual
