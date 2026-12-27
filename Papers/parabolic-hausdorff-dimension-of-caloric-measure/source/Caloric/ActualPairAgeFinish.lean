import Caloric.ActualPairPositiveLower
import Caloric.ActualPairFarOutput

/-! Literal density caps for later ages and all comparison labels.
Both use only the genuine summed release-weight cap, the actual ray
and pocket integrals, and the actual receiving-cycle time. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset intervalIntegral

lemma actual_total_attempt_unit_envelope {r:ℝ} (hr:1≤r) :
    (∫⁻ h in Ioo (0:ℝ) 1,pairTotalAttempt h r)≤
      ENNReal.ofReal (2/(3*π)+16*pairWidth^2/π^3) := by
  have hR:0<r := by linarith
  unfold pairTotalAttempt pairStay pairCross
  calc
    _≤∫⁻ h in Ioo (0:ℝ) 1,ENNReal.ofReal (realRenewalFluxEnvelope pairWidth 1 h) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro h hh
      have hN := Real.toNNReal_pos.2 hh.1
      have he := actual_release_envelope pair_points_order (x:=pairRightPoint) ⟨pair_points_order.le,le_rfl⟩ hN hR
      rw [Real.coe_toNNReal _ hh.1.le,pair_points_distance] at he
      rw [add_comm]
      exact he.trans (ENNReal.ofReal_le_ofReal (realRenewalFluxEnvelope_antitone (by norm_num) hr hh.1.le))
    _≤_ := by
      rw [←ofReal_integral_eq_lintegral_ofReal (realRenewalFluxEnvelope_integrable (w:=pairWidth) (r:=1) (by norm_num)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
        exact realRenewalFluxEnvelope_nonneg (w:=pairWidth) (r:=1) (by norm_num) hh.1.le),realRenewalFluxEnvelope_integral (by norm_num)]
      norm_num

lemma actual_closed_output_late_cap (ω:RenewalSample) (side:Bool) {r:ℝ} (hr:1≤r) :
    actualPairClosedOutput ω 0 side r≤2 := by
  have hR:0<r:=by linarith
  have hA:=actual_pairEta_cap_scalar
  have hC:=pairCap_ge_one hA.1
  have hE:=pairEta_nonneg
  unfold actualPairClosedOutput
  by_cases hCl:r∈actualPairClosedAge ω 0
  · rw [if_pos hCl,tsum_eq_zero_add' CompleteLattice.summable]
    simp only [Nat.cast_zero,sub_zero]
    have hAge : actualPairReceivedAge ω 0 0 r=r := by unfold actualPairReceivedAge;ring
    rw [hAge]
    have hCurrent := (actualPairOneReleaseOutput_total_bound ω 0 side r).trans
      (mul_le_mul_right (actual_total_attempt_unit_envelope hr) _)
    have hOlder:=actual_received_older_bound ω side hR
    have hB : (if side=false then (1:ℝ≥0∞) else 0)≤1 := by split_ifs <;> norm_num
    apply (add_le_add hB (add_le_add hCurrent (by simpa only [zero_sub] using hOlder))).trans
    rw [←ENNReal.ofReal_mul (by linarith :0≤pairCap),←ENNReal.ofReal_mul (by linarith :0≤pairCap),
      ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_one,
      ←ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) (by positivity)]
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num]
    apply ENNReal.ofReal_le_ofReal
    have he : 1+(pairCap*(2/(3*π)+16*pairWidth^2/π^3)+pairCap*pairEta)=
        pairCap*(1+2/(3*π)+16*pairWidth^2/π^3) := by linarith [actual_pairCap_identity hA.1]
    rw [he]
    apply (mul_le_mul_of_nonneg_right hA.2.le (by positivity)).trans
    have hP := Real.pi_gt_three
    have h1 : 2/(3*π)≤2/9 := by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num);linarith
    have h2 : 16*pairWidth^2/π^3≤16*pairWidth^2/27 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      nlinarith [mul_le_mul hP.le (show (3:ℝ)^2≤π^2 by nlinarith) (by norm_num :0≤(3:ℝ)^2) pi_pos.le]
    have h2' : 16*pairWidth^2/π^3≤(1/10:ℝ) := h2.trans (by norm_num [pairWidth])
    linarith
  · rw [if_neg hCl];norm_num

lemma physicalComparisonJ_older_cap {r:ℝ} (hr:0<r) (ω:RenewalSample) :
    physicalComparisonJ r ω≤pairCap*exteriorJ r+pairCap*pairEta := by
  have hA := actual_pairEta_cap_scalar
  have hC := pairCap_ge_one hA.1
  have hS:=pairS_antitone (n:=12) (by norm_num) (r:= -1) (by norm_num) (by linarith : -1≤r)
  have h0:=pairS_pos (n:=12) (by norm_num) (r:= -1) (by norm_num)
  have hE : pairS 12 r/(3*π)≤pairEta := by
    apply (div_le_div_of_nonneg_right hS (by positivity)).trans
    unfold pairEta
    rw [show 2*pairS 12 (-1)/(3*π)=2*(pairS 12 (-1)/(3*π)) by ring]
    linarith [show 0≤16*pairWidth^2/π^3*(1/25^2+1/(26*25)) by positivity,
      show 0≤pairS 12 (-1)/(3*π) from div_nonneg h0.le (by positivity)]
  have hU := (physicalComparisonJ_bounds hr ω).2.1
  unfold pairHi at hU
  exact hU.trans (by nlinarith [mul_le_mul_of_nonneg_left hE (by linarith :0≤pairCap)])

lemma actual_comparison_short_scalar {r:ℝ} (hr:0<r) (ω:RenewalSample) :
    1+physicalComparisonJ r ω≤1+pairCap*pairEta+2*pairCap/(π*√r) := by
  have hA:=actual_pairEta_cap_scalar
  have hC:=pairCap_ge_one hA.1
  have hL:=physicalComparisonJ_older_cap hr ω
  have hJ : exteriorJ r≤2/(π*√r) := by
    rw [exteriorJ_eq_inv_sqrt hr]
    have h0:0≤arctan (√r)⁻¹ := arctan_nonneg.2 (by positivity)
    have hp:0<π := pi_pos
    calc
      _≤(√r)⁻¹/π := div_le_div_of_nonneg_right (by linarith) hp.le
      _=1/(π*√r) := by ring
      _≤2/(π*√r) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hM:=mul_le_mul_of_nonneg_left hJ (by linarith :0≤pairCap)
  have he:pairCap*(2/(π*√r))=2*pairCap/(π*√r) := by ring
  rw [he] at hM
  linarith

lemma actual_comparison_late_cap (ω:RenewalSample) {r:ℝ} (hr:1≤r)
    (hCl:r∈actualPairClosedAge ω 0) (side:Bool) : actualPairClosedComparison ω 0 side r≤2 := by
  have hR:0<r:=by linarith
  have hA:=actual_pairEta_cap_scalar
  have hC:=pairCap_ge_one hA.1
  obtain ⟨hF,hR'⟩:=actual_closed_comparison_pair ω hCl
  have hJ : exteriorJ r≤1/(3*π) := by
    apply (exteriorJ_upper hR).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pairPower_rpow hR]
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hr (by norm_num)).trans_eq (Real.one_rpow _)
  have hU:=physicalComparisonJ_older_cap hR ω
  have hS : 1+physicalComparisonJ r ω≤2 := by
    have he := actual_pairCap_identity hA.1
    have hX := mul_le_mul_of_nonneg_left hJ (by linarith :0≤pairCap)
    have hY : pairCap/(3*π)≤(101/100:ℝ)/9 := by
      apply (div_le_div_of_nonneg_right hA.2.le (by positivity)).trans
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith [Real.pi_gt_three]
    rw [mul_one_div] at hX
    linarith
  cases side
  · rw [hF,show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal hS
  · rw [hR',show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)

lemma actual_comparison_medium_upper (ω:RenewalSample) {r:ℝ} (hr:r∈actualPairClosedAge ω 0)
    (hb:pairWidth^2≤r) (side:Bool) : actualPairClosedComparison ω 0 side r≤ENNReal.ofReal (2^19:ℝ) := by
  have hW:0<pairWidth := by norm_num [pairWidth]
  by_cases h:r≤1
  · have hA:=actual_pairEta_cap_scalar
    have hC:=pairCap_ge_one hA.1
    have hR:0<r:=hr.1
    have hS := actual_comparison_short_scalar hR ω
    rw [actual_pairCap_identity hA.1] at hS
    have hT : pairCap+2*pairCap/(π*√r)≤2/√r := by
      apply (le_div_iff₀ (sqrt_pos.2 hR)).2
      have hRoot:√r≤1 := by simpa using sqrt_le_sqrt h
      have hInv : 2*pairCap/π≤2*(101/100:ℝ)/3 := by
        apply (div_le_div_iff₀ pi_pos (by norm_num)).2
        nlinarith [Real.pi_gt_three]
      have hM : pairCap*√r≤(101/100:ℝ) := (mul_le_mul_of_nonneg_left hRoot (by linarith)).trans (by simpa using hA.2.le)
      have he : (pairCap+2*pairCap/(π*√r))*√r=pairCap*√r+2*pairCap/π := by
        field_simp [pi_pos.ne',ne_of_gt (sqrt_pos.2 hR)] <;> ring
      rw [he];linarith
    have hB:pairWidth≤√r := by simpa [sqrt_sq hW.le] using sqrt_le_sqrt hb
    have hUp : 2/√r≤(2^19:ℝ) := by
      apply (div_le_div_of_nonneg_left (by norm_num) hW hB).trans_eq
      norm_num [pairWidth]
    have hU:=hS.trans (hT.trans hUp)
    obtain ⟨hF,hR'⟩:=actual_closed_comparison_pair ω hr
    cases side
    · rw [hF];exact ENNReal.ofReal_le_ofReal hU
    · rw [hR'];exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact (actual_comparison_late_cap ω (le_of_not_ge h) hr side).trans (by norm_num)

lemma actual_comparison_medium_lower (ω:RenewalSample) {r:ℝ} (hr:r∈actualPairClosedAge ω 0)
    (hr25:r≤25) (side:Bool) : ENNReal.ofReal (1/100000:ℝ)≤actualPairClosedComparison ω 0 side r := by
  have hJ := (physicalComparisonJ_bounds hr.1 ω).1
  have hW:0<pairWidth := by norm_num [pairWidth]
  have hLower : ENNReal.ofReal (lowerExteriorMass r/2)≤displacedExteriorJ 0 r := by
    let E:=Ioo (1/2:ℝ) 1
    have hE:E⊆Ioo (0:ℝ) 1 := by intro z hz;exact ⟨by linarith [hz.1],hz.2⟩
    unfold displacedExteriorJ
    calc
      _=∫⁻h in E,ENNReal.ofReal (lowerExteriorMass r) := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,←ENNReal.ofReal_mul (lowerExteriorMass_nonneg hr.1)]
        congr 1;ring
      _≤∫⁻h in E,exteriorReleaseFlux h r 0 := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro h hh
        exact actual_exterior_flux_lower hh.1.le hh.2.le hr.1 (by norm_num) hW.le
      _≤_ := lintegral_mono' (Measure.restrict_mono hE le_rfl) le_rfl
  rw [adjacentExteriorJ_eq hr.1] at hLower
  have hL : ENNReal.ofReal (1/100000:ℝ)≤ENNReal.ofReal (physicalComparisonJ r ω) :=
    ((ENNReal.ofReal_le_ofReal (lowerExteriorMass_at_least hr.1 hr25)).trans hLower).trans (ENNReal.ofReal_le_ofReal hJ)
  obtain ⟨hF,hR'⟩:=actual_closed_comparison_pair ω hr
  cases side
  · rw [hF];exact hL.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · rwa [hR']

end Caloric.Actual
