import Caloric.ActualAllPoleEntrance
import Caloric.ActualStaticGapDensity

/-! Actual first static contact from outside a compact line
carrier is dominated by the two adjacent point-return laws,
uniformly in time by the literal 4/b² ray-density bound.
No required Dirichlet kernel formula is postulated. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1400000

theorem rayDensity_uniform_scaled {b:ℝ}(hb:0<b)(t:ℝ):b^2*rayDensity b t≤4:=by
  by_cases ht:0<t
  · let v:ℝ:=b^2/(2*t)
    have hv:0≤v:=by unfold v;positivity
    have hE:=Real.pow_div_factorial_le_exp (x:=v) hv 3
    norm_num at hE
    have hExp:v^3*Real.exp (-v)≤6:=by
      rw [Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).2
      linarith
    have hD:0<4*π*t^3:=by positivity
    have hS:(b^2*rayDensity b t)^2=(2/π)*(v^3*Real.exp (-v)):=by
      rw [rayDensity,if_pos ht,mul_pow,mul_pow,div_pow,sq_sqrt hD.le,←Real.exp_nat_mul]
      unfold v
      rw [show (2:ℕ)*(-b^2/(4*t))= -(b^2/(2*t)) by push_cast;field_simp [ht.ne'];ring]
      field_simp [ht.ne',Real.pi_pos.ne']
      ring
    have hB:(b^2*rayDensity b t)^2≤16:=by
      rw [hS]
      calc
        _≤(2/π)*6:=mul_le_mul_of_nonneg_left hExp (by positivity)
        _≤16:=by
          field_simp [Real.pi_pos]
          nlinarith [Real.pi_gt_three]
    have hN:0≤b^2*rayDensity b t:=mul_nonneg (sq_nonneg _) (rayDensity_nonneg hb.le t)
    nlinarith
  · simp [rayDensity,ht]

theorem rayDensity_uniform_bound {b:ℝ}(hb:0<b)(t:ℝ):rayDensity b t≤4/b^2:=by
  apply (le_div_iff₀ (sq_pos_of_pos hb)).2
  simpa only [mul_comm] using rayDensity_uniform_scaled hb t

theorem pointTimeLaw_test_uniform {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    {x y:Spatial 1}(hx:x∈C)(hy:y∉C){g:ℝ → ℝ≥0∞}(hg:Measurable g):
    (∫⁻t,g t∂pointTimeLaw x (y,timeMake 0))≤
      ENNReal.ofReal (4/(infDist y C)^2)*∫⁻t,g t∂volume:=by
  let b:=|x 0-y 0|
  have hxy:x≠y:=fun h=>hy (h ▸ hx)
  have hB:0<b:=abs_pos.2 (fun h=>hxy (spatial_one_coord_injective (sub_eq_zero.mp h)))
  have hDist:0 < infDist y C:=(infDist_pos_iff_notMem_closure hCn).1 (by simpa [hC.closure_eq] using hy)
  have hD:infDist y C≤b:=by
    have h:=infDist_le_dist_of_mem (x:=y) hx
    rw [scalar_space_one_dist,abs_sub_comm] at h
    exact h
  have hLaw:pointTimeLaw x (y,timeMake 0)=volume.withDensity (fun t=>ENNReal.ofReal (rayDensity b t)):=by
    have hne:x 0≠y 0:=fun h=>hxy (spatial_one_coord_injective h)
    rcases lt_or_gt_of_ne hne with h|h
    · rw [pointTimeLaw_right h,actual_ray_hitting_density (wienerLaw_actual 1) 0 (sub_pos.2 h)]
      unfold b;rw [abs_of_neg (sub_neg.2 h)];congr 2;ring
    · rw [pointTimeLaw_left h,actual_ray_hitting_density (wienerLaw_actual 1) 0 (sub_pos.2 h)]
      unfold b;rw [abs_of_pos (sub_pos.2 h)]
  have hR:Measurable (fun t:ℝ=>ENNReal.ofReal (rayDensity b t)):=ENNReal.measurable_ofReal.comp (rayDensity_measurable b)
  rw [hLaw,lintegral_withDensity_eq_lintegral_mul _ hR hg,←lintegral_const_mul _ hg]
  apply lintegral_mono
  intro t
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤4/b^2:=rayDensity_uniform_bound hB t
    _≤4/(infDist y C)^2:=div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hDist)
      (pow_le_pow_left₀ hDist.le hD 2)

theorem staticGroupSideTest_uniform {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    {y:Spatial 1}(hy:y∉C)(left:Bool){g:ℝ → ℝ≥0∞}(hg:Measurable g):
    (∫⁻p,staticGroupSideTest C C y left g p∂wienerMeasure 1)≤
      ENNReal.ofReal (4/(infDist y C)^2)*∫⁻t,g t∂volume:=by
  classical
  let side (x:Spatial 1):Prop:=if left then x 0<y 0 else y 0<x 0
  by_cases hex:∃x∈C,side x
  · have hSelect:∃x∈C,side x∧∀p:SpatialPath 1,p 0=0 → renewalCompactReturnTime C (y,timeMake 0) p≠⊤ → 
        side (staticContactPoint C y p) → staticContactPoint C y p=x:=by
      cases left
      · obtain ⟨x,hx,hxy,hMin⟩:=actual_right_gap_endpoint hC hy hex
        exact ⟨x,hx,hxy,fun p hp hf hs=>actual_static_contact_right_endpoint hC.isClosed hy hx hxy hMin p hp hf hs⟩
      · obtain ⟨x,hx,hxy,hMax⟩:=actual_left_gap_endpoint hC hy hex
        exact ⟨x,hx,hxy,fun p hp hf hs=>actual_static_contact_left_endpoint hC.isClosed hy hx hxy hMax p hp hf hs⟩
    obtain ⟨x,hx,hs,hChoice⟩:=hSelect
    apply (lintegral_mono_ae (f:=staticGroupSideTest C C y left g)
      (g:=fun p=>if pointReturnTime x (y,timeMake 0) p≠⊤ then g (pointReturnTime x (y,timeMake 0) p).toReal else 0) ?_).trans
    · rw [←pointTimeLaw_test x y hg]
      exact pointTimeLaw_test_uniform hC.isClosed hCn hx hy hg
    · filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
      unfold staticGroupSideTest staticGroupTest
      by_cases hSide:side (staticContactPoint C y p)
      · rw [if_pos hSide]
        by_cases hf:renewalCompactReturnTime C (y,timeMake 0) p≠⊤
        · have hEq:=hChoice p hp hf hSide
          have he:=staticContact_time_eq_point hC.isClosed hx p hf hEq
          rw [if_pos ⟨hf,by rw [hEq];exact hx⟩,←he,if_pos hf]
        · rw [if_neg (fun h=>hf h.1)];exact zero_le
      · rw [if_neg hSide];exact zero_le
  · have he:staticGroupSideTest C C y left g=(fun _=>0) := by
      funext p
      unfold staticGroupSideTest staticGroupTest
      by_cases hs:side (staticContactPoint C y p)
      · rw [if_pos hs]
        apply if_neg
        intro hf
        exact hex ⟨staticContactPoint C y p,staticContactPoint_mem hC.isClosed y p hf.1,hs⟩
      · rw [if_neg hs]
    rw [he,lintegral_zero];exact zero_le

theorem staticAllPoleTest_uniform {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    {y:Spatial 1}(hy:y∉C){g:ℝ → ℝ≥0∞}(hg:Measurable g):
    (∫⁻p,staticGroupTest C C y g p∂wienerMeasure 1)≤
      ENNReal.ofReal (8/(infDist y C)^2)*∫⁻t,g t∂volume:=by
  classical
  have he(p:SpatialPath 1):staticGroupTest C C y g p=
      staticGroupSideTest C C y false g p+staticGroupSideTest C C y true g p:=by
    unfold staticGroupSideTest staticGroupTest
    by_cases h:renewalCompactReturnTime C (y,timeMake 0) p≠⊤∧staticContactPoint C y p∈C
    · rw [if_pos h]
      have hne:staticContactPoint C y p 0≠y 0:=fun hh=>hy
        (spatial_one_coord_injective hh ▸ staticContactPoint_mem hC.isClosed y p h.1)
      rcases lt_or_gt_of_ne hne with hl|hr
      · simp [hl,not_lt_of_ge hl.le]
      · simp [hr,not_lt_of_ge hr.le]
    · simp [h]
  simp_rw [he]
  rw [lintegral_add_left (staticGroupSideTest_measurable hC.isClosed hC.isClosed.measurableSet y false hg)]
  apply (add_le_add (staticGroupSideTest_uniform hC hCn hy false hg)
    (staticGroupSideTest_uniform hC hCn hy true hg)).trans_eq
  rw [←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2;ring

end Caloric.Actual
