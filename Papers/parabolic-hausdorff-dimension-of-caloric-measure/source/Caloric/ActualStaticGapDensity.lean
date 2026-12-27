import Caloric.ActualStaticGapEndpoints
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Genuine static contact measure to a selected compact group,
dominated by the two actual adjacent point-hitting laws. This gives
absolute continuity and the source Gaussian upper envelope without
a separate interior Dirichlet spectral assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Metric

def staticGroupEnvelope (U:Set (Spatial 1)) (y:Spatial 1) (r:ℝ):ℝ≥0∞ :=
  if 0<r then ENNReal.ofReal (4/r*exp (-(infDist y U)^2/(8*r))) else 0

lemma staticGroupEnvelope_measurable (U:Set (Spatial 1)) :
    Measurable (fun z:Spatial 1×ℝ=>staticGroupEnvelope U z.1 z.2) := by
  unfold staticGroupEnvelope
  have hd : Measurable (fun z:Spatial 1×ℝ=>infDist z.1 U) := (continuous_infDist_pt (s:=U)).measurable.comp measurable_fst
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const

lemma rayDensity_gaussian_split {b r w:ℝ}(hb:0<b)(hr:0<r)(hw:0≤w)(hwb:w≤b):
    rayDensity b r≤2/r*exp (-w^2/(8*r)) := by
  have hS:0<√r:=sqrt_pos.2 hr
  have hE:0≤b^2/(8*r):=by positivity
  have hExp:=Real.add_one_le_exp (b^2/(8*r))
  have hB:b≤2*√r*(1+b^2/(8*r)) := by
    have hR:0<8*r:=by positivity
    have hEq:2*√r*(1+b^2/(8*r))=(2*√r*(8*r+b^2))/(8*r) := by field_simp [hR.ne'] <;> ring
    rw [hEq]
    apply (le_div_iff₀ hR).2
    have hs : 0≤b^2-4*b*√r+4*r := by
      nlinarith [sq_nonneg (b-2*√r),sq_sqrt hr.le]
    have hEqS : b*(√r)^2=b*r := congrArg (fun v:ℝ=>b*v) (sq_sqrt hr.le)
    nlinarith [mul_nonneg hs hS.le,mul_nonneg (sqrt_nonneg r) hr.le,hEqS]
  have hB':b*exp (-b^2/(8*r))≤2*√r := by
    rw [show -b^2/(8*r)= -(b^2/(8*r)) by ring,exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).2
    exact hB.trans (mul_le_mul_of_nonneg_left (by linarith :1+b^2/(8*r)≤exp (b^2/(8*r))) (by positivity))
  have hR:√(4*π*r^3)=2*√π*√r*r := by
    have hL:=sq_sqrt (show 0≤4*π*r^3 by positivity)
    have hV:(2*√π*√r*r)^2=4*π*r^3 := by
      rw [mul_pow,mul_pow,mul_pow,sq_sqrt pi_pos.le,sq_sqrt hr.le];ring
    have hAbs:=(sq_eq_sq_iff_abs_eq_abs _ _).mp (hL.trans hV.symm)
    rw [abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (by positivity)] at hAbs
    exact hAbs
  have hP:1≤√π:=by simpa using sqrt_le_sqrt (show (1:ℝ)≤π from by linarith [pi_gt_three])
  have he:exp (-b^2/(4*r))=exp (-b^2/(8*r))*exp (-b^2/(8*r)) := by rw [←exp_add];congr 1;ring
  have hA: b*exp (-b^2/(8*r))/√(4*π*r^3)≤2/r := by
    rw [hR]
    apply (div_le_div_iff₀ (by positivity) hr).2
    nlinarith [mul_le_mul_of_nonneg_right hB' hr.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hS.le) hr.le]
  unfold rayDensity
  rw [if_pos hr,he]
  have hEq:b/√(4*π*r^3)*(exp (-b^2/(8*r))*exp (-b^2/(8*r)))=
      (b*exp (-b^2/(8*r))/√(4*π*r^3))*exp (-b^2/(8*r)) := by ring
  rw [hEq]
  have hSq := neg_le_neg (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw hwb 2) (by positivity :0≤8*r))
  have hExp' : exp (-b^2/(8*r))≤exp (-w^2/(8*r)) := by
    apply exp_le_exp.mpr
    simpa only [neg_div] using hSq
  exact mul_le_mul hA hExp' (exp_nonneg _) (by positivity)

lemma pointTimeLaw_test (x y:Spatial 1) {g:ℝ→ℝ≥0∞} (hg:Measurable g):
    (∫⁻t,g t∂pointTimeLaw x (y,timeMake 0))=
      ∫⁻p,if pointReturnTime x (y,timeMake 0) p≠⊤ then g (pointReturnTime x (y,timeMake 0) p).toReal else 0∂wienerMeasure 1 := by
  unfold pointTimeLaw
  have hτ:Measurable (pointReturnTime x (y,timeMake 0)):=exitTime_measurable (pointReturnDomain_open x) _
  have hm : Measurable (fun p:SpatialPath 1=>(pointReturnTime x (y,timeMake 0) p).toReal) :=
    ENNReal.measurable_toReal.comp hτ
  have hSet : MeasurableSet {p:SpatialPath 1 | pointReturnTime x (y,timeMake 0) p≠⊤} :=
    (measurableSet_eq_fun hτ measurable_const).compl
  rw [lintegral_map hg hm,←lintegral_indicator hSet]
  apply lintegral_congr
  intro p
  by_cases hp:pointReturnTime x (y,timeMake 0) p=⊤ <;> simp [hp]

lemma pointTimeLaw_test_envelope {U:Set (Spatial 1)} {x y:Spatial 1}(hx:x∈U)(hxy:x≠y)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g):
    (∫⁻t,g t∂pointTimeLaw x (y,timeMake 0))≤
      ∫⁻t,ENNReal.ofReal (if 0<t then 2/t*exp (-(infDist y U)^2/(8*t)) else 0)*g t := by
  let b:=|x 0-y 0|
  have hB:0<b:=abs_pos.2 (fun h=>hxy (spatial_one_coord_injective (sub_eq_zero.mp h)))
  have hD:infDist y U≤b := by
    have h:=infDist_le_dist_of_mem (x:=y) hx
    rw [scalar_space_one_dist,abs_sub_comm] at h
    exact h
  have hLaw:pointTimeLaw x (y,timeMake 0)=
      volume.withDensity (fun r=>ENNReal.ofReal (rayDensity b r)) := by
    have hne:x 0≠y 0:=fun h=>hxy (spatial_one_coord_injective h)
    rcases lt_or_gt_of_ne hne with h|h
    · rw [pointTimeLaw_right h,actual_ray_hitting_density (wienerLaw_actual 1) 0 (sub_pos.2 h)]
      unfold b;rw [abs_of_neg (sub_neg.2 h)];congr 2;ring
    · rw [pointTimeLaw_left h,actual_ray_hitting_density (wienerLaw_actual 1) 0 (sub_pos.2 h)]
      unfold b;rw [abs_of_pos (sub_pos.2 h)]
  have hR : Measurable (fun r=>ENNReal.ofReal (rayDensity b r)) :=
    ENNReal.measurable_ofReal.comp (rayDensity_measurable _)
  rw [hLaw,lintegral_withDensity_eq_lintegral_mul _ hR hg]
  apply lintegral_mono
  intro r
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  by_cases hr:0<r
  · rw [if_pos hr];exact rayDensity_gaussian_split hB hr infDist_nonneg hD
  · simp [rayDensity,hr]

def staticGroupTest (C U:Set (Spatial 1)) (y:Spatial 1) (g:ℝ→ℝ≥0∞) (p:SpatialPath 1):ℝ≥0∞ := by
  classical
  exact if renewalCompactReturnTime C (y,timeMake 0) p≠⊤∧staticContactPoint C y p∈U then
    g (renewalCompactReturnTime C (y,timeMake 0) p).toReal else 0

def staticGroupSideTest (C U:Set (Spatial 1)) (y:Spatial 1) (left:Bool) (g:ℝ→ℝ≥0∞) (p:SpatialPath 1):ℝ≥0∞ :=
  if (if left then staticContactPoint C y p 0<y 0 else y 0<staticContactPoint C y p 0) then
    staticGroupTest C U y g p else 0

lemma staticGroupTest_measurable {C U:Set (Spatial 1)}(hC:IsClosed C)(hU:MeasurableSet U)
    (y:Spatial 1){g:ℝ→ℝ≥0∞}(hg:Measurable g):Measurable (staticGroupTest C U y g) := by
  have hT:Measurable (renewalCompactReturnTime C (y,timeMake 0)):=exitTime_measurable (renewalCompactReturnDomain_open hC) _
  have hX:Measurable (staticContactPoint C y):=staticContactPoint_measurable hC |>.comp (measurable_const.prodMk measurable_id)
  classical
  unfold staticGroupTest
  exact Measurable.ite ((measurableSet_eq_fun hT measurable_const).compl.inter (hX hU))
    (hg.comp (ENNReal.measurable_toReal.comp hT)) measurable_const

lemma staticGroupSideTest_measurable {C U:Set (Spatial 1)}(hC:IsClosed C)(hU:MeasurableSet U)
    (y:Spatial 1)(left:Bool){g:ℝ→ℝ≥0∞}(hg:Measurable g):Measurable (staticGroupSideTest C U y left g) := by
  have hX:Measurable (fun p=>staticContactPoint C y p 0):=(PiLp.continuous_apply 2 _ 0).measurable.comp
    (staticContactPoint_measurable hC |>.comp (measurable_const.prodMk measurable_id))
  cases left
  · exact Measurable.ite (measurableSet_lt measurable_const hX) (staticGroupTest_measurable hC hU y hg) measurable_const
  · exact Measurable.ite (measurableSet_lt hX measurable_const) (staticGroupTest_measurable hC hU y hg) measurable_const

/-- Each adjacent side is controlled by its own actual point-time
law; if no endpoint on that side belongs to U its contribution
vanishes. -/
lemma staticGroupSideTest_le {C U:Set (Spatial 1)}(hC:IsCompact C)(hU:MeasurableSet U)
    {y:Spatial 1}(hy:y∉C)(left:Bool){g:ℝ→ℝ≥0∞}(hg:Measurable g):
    (∫⁻p,staticGroupSideTest C U y left g p∂wienerMeasure 1)≤
      ∫⁻t,ENNReal.ofReal (if 0<t then 2/t*exp (-(infDist y U)^2/(8*t)) else 0)*g t := by
  classical
  let side (x:Spatial 1):Prop:=if left then x 0<y 0 else y 0<x 0
  by_cases hex:∃x∈C,side x
  · have hSelect:∃x∈C,side x∧∀p:SpatialPath 1,p 0=0→ renewalCompactReturnTime C (y,timeMake 0) p≠⊤→
        side (staticContactPoint C y p)→ staticContactPoint C y p=x := by
      cases left
      · obtain ⟨x,hx,hxy,hMin⟩:=actual_right_gap_endpoint hC hy hex
        exact ⟨x,hx,hxy,fun p hp hf hs=>actual_static_contact_right_endpoint hC.isClosed hy hx hxy hMin p hp hf hs⟩
      · obtain ⟨x,hx,hxy,hMax⟩:=actual_left_gap_endpoint hC hy hex
        exact ⟨x,hx,hxy,fun p hp hf hs=>actual_static_contact_left_endpoint hC.isClosed hy hx hxy hMax p hp hf hs⟩
    obtain ⟨x,hx,hs,hChoice⟩:=hSelect
    have hxy:x≠y:=fun h=>hy (h ▸ hx)
    by_cases hxU:x∈U
    · apply (lintegral_mono_ae (f:=staticGroupSideTest C U y left g)
        (g:=fun p=>if pointReturnTime x (y,timeMake 0) p≠⊤ then g (pointReturnTime x (y,timeMake 0) p).toReal else 0) ?_).trans
      · rw [←pointTimeLaw_test x y hg]
        exact pointTimeLaw_test_envelope hxU hxy hg
      · filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
        unfold staticGroupSideTest staticGroupTest
        by_cases hSide:side (staticContactPoint C y p)
        · rw [if_pos hSide]
          by_cases hf:renewalCompactReturnTime C (y,timeMake 0) p≠⊤
          · have hEq:=hChoice p hp hf hSide
            have he:=staticContact_time_eq_point hC.isClosed hx p hf hEq
            rw [if_pos ⟨hf,by rw [hEq];exact hxU⟩,←he,if_pos hf]
          · rw [if_neg (fun h=>hf h.1)];exact zero_le
        · rw [if_neg hSide];exact zero_le
    · have he:staticGroupSideTest C U y left g=ᵐ[wienerMeasure 1](fun _=>0) := by
        filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
        unfold staticGroupSideTest staticGroupTest
        by_cases hs:side (staticContactPoint C y p)
        · rw [if_pos hs]
          by_cases hf:renewalCompactReturnTime C (y,timeMake 0) p≠⊤
          · have he:=hChoice p hp hf hs
            rw [if_neg (fun h=>hxU (he ▸ h.2))]
          · rw [if_neg (fun h=>hf h.1)]
        · rw [if_neg hs]
      rw [lintegral_congr_ae he,lintegral_zero];exact zero_le
  · have he:staticGroupSideTest C U y left g=(fun _=>0) := by
      funext p
      unfold staticGroupSideTest staticGroupTest
      by_cases hs:side (staticContactPoint C y p)
      · rw [if_pos hs]
        apply if_neg
        intro hf
        exact hex ⟨staticContactPoint C y p,staticContactPoint_mem hC.isClosed y p hf.1,hs⟩
      · rw [if_neg hs]
    rw [he,lintegral_zero];exact zero_le

/-- Original literal static output-density bound. The actual
hit test is dominated on every nonnegative measurable time test,
which simultaneously proves absolute continuity. -/
theorem actual_static_group_density_bound {C U:Set (Spatial 1)}(hC:IsCompact C)(hU:MeasurableSet U)
    {y:Spatial 1}(hy:y∉C){g:ℝ→ℝ≥0∞}(hg:Measurable g):
    (∫⁻p,staticGroupTest C U y g p∂wienerMeasure 1)≤
      ∫⁻t,staticGroupEnvelope U y t*g t := by
  classical
  have he(p:SpatialPath 1):staticGroupTest C U y g p=
      staticGroupSideTest C U y false g p+staticGroupSideTest C U y true g p := by
    unfold staticGroupSideTest staticGroupTest
    by_cases h:renewalCompactReturnTime C (y,timeMake 0) p≠⊤∧staticContactPoint C y p∈U
    · rw [if_pos h]
      have hne:staticContactPoint C y p 0≠y 0 := fun hh=>hy
        (spatial_one_coord_injective hh ▸ staticContactPoint_mem hC.isClosed y p h.1)
      rcases lt_or_gt_of_ne hne with hl|hr
      · simp [hl,not_lt_of_ge hl.le]
      · simp [hr,not_lt_of_ge hr.le]
    · simp [h]
  simp_rw [he]
  rw [lintegral_add_left (staticGroupSideTest_measurable hC.isClosed hU y false hg)]
  apply (add_le_add (staticGroupSideTest_le hC hU hy false hg) (staticGroupSideTest_le hC hU hy true hg)).trans_eq
  let F (t:ℝ):ℝ≥0∞:=ENNReal.ofReal (if 0<t then 2/t*exp (-(infDist y U)^2/(8*t)) else 0)*g t
  have hM : Measurable (fun t:ℝ=>2/t*exp (-(infDist y U)^2/(8*t))) := by fun_prop
  have hI : Measurable (fun t:ℝ=>if 0<t then 2/t*exp (-(infDist y U)^2/(8*t)) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) hM measurable_const
  have hF:Measurable F:=(ENNReal.measurable_ofReal.comp hI).mul hg
  rw [←lintegral_add_left hF]
  apply lintegral_congr
  intro t
  unfold F staticGroupEnvelope
  by_cases ht:0<t
  · rw [if_pos ht,if_pos ht,←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2;ring
  · simp [ht]

end Caloric.Actual
