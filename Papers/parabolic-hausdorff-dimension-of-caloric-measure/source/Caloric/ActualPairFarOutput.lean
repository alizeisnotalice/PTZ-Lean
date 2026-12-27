import Caloric.ActualFarExterior
import Caloric.ActualPairOutput

/-! Far-age bounds of the original entropy proof, using the true
weighted release responses at every actual closure. The denominator is
controlled by the displaced exterior response, not by assuming the
starting side or a model distribution. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral Finset
set_option maxHeartbeats 900000

lemma actual_label_exterior_sandwich {h r:ℝ} (hh:0<h) (hr:0<r) (i j:Bool) :
    exteriorReleaseFlux h r pairWidth≤pairLabelAttempt i j h r∧
      pairLabelAttempt i j h r≤exteriorReleaseFlux h r 0+pocketDensityEnvelope pairLeftPoint pairRightPoint r := by
  have hN := Real.toNNReal_pos.2 hh
  have hW:0<pairWidth := by norm_num [pairWidth]
  have hAdj := exteriorReleaseFlux_displaced_le hN hW.le r
  rw [Real.coe_toNNReal _ hh.le] at hAdj
  unfold pairLabelAttempt
  split_ifs
  · unfold pairStay
    rw [releaseRightFlux_split pair_points_order,sub_self,Real.coe_toNNReal _ hh.le]
    exact ⟨hAdj.trans le_self_add,add_le_add le_rfl (pocketReleaseRightFlux_bound hN r)⟩
  · unfold pairCross
    rw [releaseLeftFlux_split pair_points_order,pair_points_distance,Real.coe_toNNReal _ hh.le]
    exact ⟨le_self_add,add_le_add hAdj (pocketReleaseLeftFlux_bound hN r)⟩

lemma actual_release_response_sandwich (ω:RenewalSample) (k:ℤ) (side:Bool) {r:ℝ} (hr:0<r) :
    displacedExteriorJ pairWidth r≤actualPairOneReleaseOutput ω k side r∧
    actualPairOneReleaseOutput ω k side r≤ENNReal.ofReal pairCap*
      (ENNReal.ofReal (exteriorJ r)+pocketDensityEnvelope pairLeftPoint pairRightPoint r) := by
  unfold displacedExteriorJ actualPairOneReleaseOutput
  have hA := pairCap_ge_one actual_pairEta_cap_scalar.1
  constructor
  · apply setLIntegral_mono' measurableSet_Ioo
    intro h hh
    have hL := (actual_label_exterior_sandwich hh.1 hr side false).1
    have hR := (actual_label_exterior_sandwich hh.1 hr side true).1
    have hW := (actual_pair_label_sum_cap ω k hh).1
    calc
      _≤exteriorReleaseFlux h r pairWidth*(pairLabelSteady ω false k h+pairLabelSteady ω true k h) := by
        simpa using mul_le_mul_right hW (exteriorReleaseFlux h r pairWidth)
      _≤_ := by rw [mul_add];exact add_le_add (mul_le_mul_left hL _) (mul_le_mul_left hR _)
  · let G h := exteriorReleaseFlux h r 0+pocketDensityEnvelope pairLeftPoint pairRightPoint r
    let K : ℝ→ℝ≥0∞ := (fun p:ℝ×ℝ=>exteriorReleaseFlux p.1 p.2 0) ∘ (fun h:ℝ=>(h,r))
    have hArg : Measurable (fun h:ℝ=>(h,r)) := measurable_id.prodMk measurable_const
    have hK : Measurable K := exteriorReleaseFlux_joint_measurable.comp hArg
    have hG : Measurable G := hK.add measurable_const
    calc
      _≤∫⁻ h in Ioo (0:ℝ) 1,G h*ENNReal.ofReal pairCap := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro h hh
        have hL := (actual_label_exterior_sandwich hh.1 hr side false).2
        have hR := (actual_label_exterior_sandwich hh.1 hr side true).2
        apply (add_le_add (mul_le_mul_left hL _) (mul_le_mul_left hR _)).trans
        rw [←mul_add]
        exact mul_le_mul_right (actual_pair_label_sum_cap ω k hh).2 _
      _=_ := by
        rw [lintegral_mul_const _ hG]
        change (∫⁻h in Ioo (0:ℝ) 1,K h+pocketDensityEnvelope pairLeftPoint pairRightPoint r)*ENNReal.ofReal pairCap=_
        rw [lintegral_add_left hK,
          lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
        norm_num
        change (displacedExteriorJ 0 r+pocketDensityEnvelope pairLeftPoint pairRightPoint r)*ENNReal.ofReal pairCap=_
        rw [adjacentExteriorJ_eq hr,mul_comm]

lemma actual_far_pocket_to_exterior {r:ℝ} (hr:25≤r) :
    pocketDensityEnvelope pairLeftPoint pairRightPoint r≤ENNReal.ofReal (6*pairWidth^2*exteriorJ r) := by
  have hR:0<r := by linarith
  have hW:0<pairWidth := by norm_num [pairWidth]
  have hP := Real.pi_gt_three
  have hL := exteriorJ_far_lower hr
  unfold pocketDensityEnvelope
  rw [if_pos hR,pair_points_distance]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_left hL (by positivity :0≤6*pairWidth^2))
  rw [pairPower_rpow hR,show (-3/2:ℝ)= -(3/2) by ring,Real.rpow_neg hR.le]
  have hPow : r^(3/2:ℝ)=r*√r := by rw [show (3/2:ℝ)=1+1/2 by ring,rpow_add hR,rpow_one,←sqrt_eq_rpow]
  rw [hPow]
  have hS : 5≤√r := by have h := sqrt_le_sqrt hr;rw [show √(25:ℝ)=5 by norm_num] at h;exact h
  have he : 6*pairWidth^2*((r*√r)⁻¹/(6*π))=pairWidth^2/(π*r*√r) := by ring
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hBig:8≤π^2*√r := by
    have hP2:9≤π^2 := by nlinarith
    have hM:=mul_le_mul hP2 hS (by norm_num :0≤(5:ℝ)) (by positivity :0≤π^2)
    linarith
  have hM:=mul_le_mul_of_nonneg_left hBig (show 0≤pairWidth^2*π*r*√r by positivity)
  have hEq : (pairWidth^2*π*r*√r)*(π^2*√r)=pairWidth^2*(π^3*r^2) := by
    calc
      _=pairWidth^2*π^3*r*(√r)^2 := by ring
      _=_ := by rw [sq_sqrt hR.le];ring
  rw [hEq] at hM
  convert hM using 1 <;> ring

lemma actual_each_far_release_bounds (ω:RenewalSample) (k:ℤ) (side:Bool) {r:ℝ} (hr:25≤r) :
    ENNReal.ofReal ((1-3*pairWidth)*exteriorJ r)≤actualPairOneReleaseOutput ω k side r∧
    actualPairOneReleaseOutput ω k side r≤ENNReal.ofReal (pairCap*(1+6*pairWidth^2)*exteriorJ r) := by
  have hR:0<r:=by linarith
  have hA:=pairCap_ge_one actual_pairEta_cap_scalar.1
  have hJ:=exteriorJ_pos hR
  obtain ⟨hl,hu⟩:=actual_release_response_sandwich ω k side hR
  refine ⟨(actual_displacedExteriorJ_far_lower hr).trans hl,?_⟩
  apply hu.trans
  apply (mul_le_mul_right (add_le_add le_rfl (actual_far_pocket_to_exterior hr)) _).trans_eq
  rw [←ENNReal.ofReal_add hJ.le (by positivity),←ENNReal.ofReal_mul (by linarith :0≤pairCap)]
  congr 1 <;> ring

lemma actual_far_release_ratio (ω:RenewalSample) (k:ℤ) {r:ℝ} (hr:25≤r) :
    actualPairOneReleaseOutput ω k false r≤(3/2:ℝ≥0∞)*actualPairOneReleaseOutput ω k true r := by
  have hA:=actual_pairEta_cap_scalar
  have hJ:=exteriorJ_pos (by linarith :0<r)
  have hW:0<pairWidth:=by norm_num [pairWidth]
  have hS : pairCap*(1+6*pairWidth^2)≤(3/2:ℝ)*(1-3*pairWidth) := by
    apply (mul_le_mul_of_nonneg_right hA.2.le (by positivity :0≤1+6*pairWidth^2)).trans
    norm_num [pairWidth]
  have hL:0≤(1-3*pairWidth)*exteriorJ r := by unfold pairWidth;positivity
  calc
    _≤ENNReal.ofReal (pairCap*(1+6*pairWidth^2)*exteriorJ r) := (actual_each_far_release_bounds ω k false hr).2
    _≤ENNReal.ofReal ((3/2:ℝ)*((1-3*pairWidth)*exteriorJ r)) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_right hS hJ.le]
    _≤_ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3/2)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num :0<(2:ℝ))]
      norm_num
      exact mul_le_mul_right (actual_each_far_release_bounds ω k true hr).1 _

lemma physical_far_age_lower (ω:RenewalSample) (k:ℕ) (r:ℝ) :
    r+(k:ℝ)*pairSpacing≤actualPairReceivedAge ω (-(k:ℤ)) 0 r := by
  rw [actualPairReceivedAge_zero]
  linarith [olderPalmExcess_nonneg ω k]

lemma actual_far_nominal_tail {r:ℝ} (hr:25≤r) :
    (∑'k:ℕ,pairPower (r+(k:ℝ)*pairSpacing))≤1/125+2/(5*pairSpacing) := by
  have hR:0<r := by linarith
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  let f (k:ℕ) := affineDecay r pairSpacing (3/2) k
  have he (k:ℕ) : pairPower (r+(k:ℝ)*pairSpacing)=f k := by
    rw [pairPower_rpow (by positivity)]
    unfold f affineDecay
    congr 1 <;> ring
  simp_rw [he]
  have hs:Summable f:=affineDecay_summable hR (by norm_num [pairSpacing]) (by norm_num)
  have hTail := (affineDecay_tsum_bounds hR (P:=pairSpacing) (a:=3/2) (by norm_num [pairSpacing]) (by norm_num)).2
  rw [←hs.sum_add_tsum_nat_add 1,sum_range_one]
  have h0 : f 0≤1/125 := by
    unfold f affineDecay
    simp only [Nat.cast_zero,mul_zero,add_zero]
    calc
      _≤(25:ℝ)^(-(3/2):ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hr (by norm_num)
      _=1/125 := by
        rw [Real.rpow_neg (by norm_num :0≤(25:ℝ)),
          show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by norm_num :0<(25:ℝ)),rpow_one,←sqrt_eq_rpow]
        norm_num
  have hT := hTail.trans (show r^(1-3/2:ℝ)/(pairSpacing*(3/2-1))≤2/(5*pairSpacing) by
    rw [show (1-3/2:ℝ)= -(1/2) by norm_num]
    have hS : 5≤√r := by have h := sqrt_le_sqrt hr;rw [show √(25:ℝ)=5 by norm_num] at h;exact h
    rw [Real.rpow_neg hR.le,←sqrt_eq_rpow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    field_simp [ne_of_gt (sqrt_pos.2 hR),hP.ne']
    nlinarith)
  exact add_le_add h0 hT

theorem actual_far_output_ratio (ω:RenewalSample) {r:ℝ} (hr:r∈actualPairClosedAge ω 0) (hR:25≤r) :
    actualPairClosedOutput ω 0 false r≤1+(3/2:ℝ≥0∞)*actualPairClosedOutput ω 0 true r := by
  unfold actualPairClosedOutput
  simp only [if_pos hr,if_pos rfl,if_true,if_neg (by decide : true≠false),zero_add,zero_sub]
  apply add_le_add le_rfl
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  apply actual_far_release_ratio ω _
  have hAge:=physical_far_age_lower ω k r
  have h0:0≤(k:ℝ)*pairSpacing := by unfold pairSpacing;positivity
  linarith

theorem actual_far_second_label_small (ω:RenewalSample) {r:ℝ} (hr:r∈actualPairClosedAge ω 0) (hR:25≤r) :
    actualPairClosedOutput ω 0 true r≤1/16 := by
  have hA:=actual_pairEta_cap_scalar
  have hC:=pairCap_ge_one hA.1
  have hW:0<pairWidth:=by norm_num [pairWidth]
  let c := pairCap*(1+6*pairWidth^2)/(3*π)
  have hc:0<c := by unfold c;positivity
  unfold actualPairClosedOutput
  simp only [if_pos hr,if_neg (by decide : true≠false),zero_add,zero_sub]
  calc
    _≤∑' k:ℕ,ENNReal.ofReal (c*pairPower (r+(k:ℝ)*pairSpacing)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      let s := actualPairReceivedAge ω (-(k:ℤ)) 0 r
      have hs : r+(k:ℝ)*pairSpacing≤s := physical_far_age_lower ω k r
      have hN : 25≤s := by unfold pairSpacing at hs;linarith [show (0:ℝ)≤k by positivity]
      have h0:0<r+(k:ℝ)*pairSpacing := by unfold pairSpacing;positivity
      have hE := (actual_each_far_release_bounds ω (-(k:ℤ)) true hN).2
      apply hE.trans
      have hJ := (exteriorJ_upper (by linarith :0<s)).trans (div_le_div_of_nonneg_right (pairPower_antitone h0 hs) (by positivity))
      apply ENNReal.ofReal_le_ofReal
      unfold c
      apply (mul_le_mul_of_nonneg_left hJ (by positivity)).trans_eq
      ring
    _≤ENNReal.ofReal (c*(1/125+2/(5*pairSpacing))) := by
      simp_rw [ENNReal.ofReal_mul hc.le]
      rw [ENNReal.tsum_mul_left]
      have hs : Summable (fun k:ℕ=>pairPower (r+(k:ℝ)*pairSpacing)) := by
        have he (k:ℕ) : pairPower (r+(k:ℝ)*pairSpacing)=affineDecay r pairSpacing (3/2) k := by
          rw [pairPower_rpow (by unfold pairSpacing;positivity)]
          unfold affineDecay;congr 1 <;> ring
        simp_rw [he]
        exact affineDecay_summable (by linarith) (by norm_num [pairSpacing]) (by norm_num)
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>(pairPower_pos (by unfold pairSpacing;positivity)).le) hs]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (actual_far_nominal_tail hR)) _
    _≤1/16 := by
      rw [show (1/16:ℝ≥0∞)=ENNReal.ofReal (1/16:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num :0<(16:ℝ))];norm_num]
      apply ENNReal.ofReal_le_ofReal
      unfold c
      have hP:=Real.pi_gt_three
      have hc' : pairCap*(1+6*pairWidth^2)≤(101/100:ℝ)*(1+6*pairWidth^2) := mul_le_mul_of_nonneg_right hA.2.le (by positivity)
      norm_num [pairWidth,pairSpacing] at *
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith

end Caloric.Actual
