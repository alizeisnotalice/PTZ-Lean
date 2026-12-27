import Caloric.ActualPairAgeUpper
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Actual lower bounds on both endpoint densities for b²≤age≤25.
Only the exterior ray part is used, regardless of release label. The
source constants 1/12 and 1/8 follow from simple strict rational
π/e estimates and no pocket asymptotics. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral Finset
set_option maxHeartbeats 600000

lemma releaseGaussian_source_lower {h u d:ℝ} (hh:1/2≤h) (hh1:h≤1)
    (hu:0≤u) (hu1:u≤1) (hd:0≤d) (hd1:d≤pairWidth) :
    (1/12:ℝ)≤releaseGaussian h (u+d) := by
  have hP := Real.pi_lt_four
  have hp := Real.pi_pos
  have hb : pairWidth≤1/4 := by norm_num [pairWidth]
  have hRoot : √(4*π*h)≤4 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ)≤4)).2
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 hh1)]
  have hD : 0<4*h := by linarith
  have hx : (u+d)^2≤4*h := by
    have hS := pow_le_pow_left₀ (show 0≤u+d by linarith) (show u+d≤5/4 by linarith) 2
    linarith
  have hExp : (1/3:ℝ)≤exp (-(u+d)^2/(4*h)) := by
    have he : -(1:ℝ)≤-(u+d)^2/(4*h) := by
      apply (le_div_iff₀ hD).2
      linarith
    apply le_trans _ (exp_le_exp.mpr he)
    rw [exp_neg]
    have hE : exp (1:ℝ)≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos (1:ℝ)) hE
  unfold releaseGaussian
  have hInv : (1/4:ℝ)≤(√(4*π*h))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity :0<√(4*π*h)) hRoot
  have hM:=mul_le_mul hInv hExp (by norm_num :0≤(1/3:ℝ)) (by positivity :0≤(√(4*π*h))⁻¹)
  exact (show (1/12:ℝ)=(1/4)*(1/3) by norm_num).le.trans hM

lemma rayDensity_source_lower {r u:ℝ} (hr:0<r) (hu:0≤u) (huR:u≤√r) :
    u/(8*r^(3/2:ℝ))≤rayDensity u r := by
  have hp := Real.pi_pos
  have hP := Real.pi_lt_four
  have hS : u^2≤r := by
    have hh := pow_le_pow_left₀ hu huR 2
    rwa [sq_sqrt hr.le] at hh
  have hExp : (1/2:ℝ)≤exp (-u^2/(4*r)) := by
    have h : -(1/4:ℝ)≤ -u^2/(4*r) := (le_div_iff₀ (by positivity)).2 (by linarith)
    apply le_trans _ (exp_le_exp.mpr h)
    have hE : exp (1/4:ℝ)≤2 := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (4:ℕ)≠0)).mp
      rw [←Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat,show (4:ℝ)*(1/4)=1 by ring]
      exact Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ)≤16)
    rw [exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos (1/4:ℝ)) hE
  have hSqrt:√(r^3)=r^(3/2:ℝ):=by
    rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul hr.le]
    norm_num
  have hR : √(4*π*r^3)=2*√π*r^(3/2:ℝ) := by
    rw [sqrt_mul (by positivity :0≤4*π),sqrt_mul (by norm_num :0≤(4:ℝ)) π,hSqrt]
    norm_num
  have hD : √(4*π*r^3)≤4*r^(3/2:ℝ) := by
    rw [hR]
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hr.le _)
    have h : √π≤2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num;exact hP.le)
    linarith
  unfold rayDensity
  rw [if_pos hr]
  have hD' : u/(4*r^(3/2:ℝ))≤u/√(4*π*r^3) :=
    div_le_div_of_nonneg_left hu (by positivity) hD
  have hM := mul_le_mul hD' hExp (by norm_num) (by positivity :0≤u/√(4*π*r^3))
  apply le_trans _ hM
  ring_nf
  exact le_rfl

def lowerExteriorMass (r:ℝ) := min 1 r/(192*r^(3/2:ℝ))

/-- Per-residual lower halfline contribution of the displaced ray; h
runs through [1/2,1], y runs through [0,min(1,√r)]. -/
theorem actual_exterior_flux_lower {h r d:ℝ} (hh:1/2≤h) (hh1:h≤1)
    (hr:0<r) (hd:0≤d) (hd1:d≤pairWidth) :
    ENNReal.ofReal (lowerExteriorMass r)≤exteriorReleaseFlux h r d := by
  let m := min 1 (√r)
  have hm:0<m := lt_min (by norm_num) (sqrt_pos.2 hr)
  let F (z:ℝ) := z/(96*r^(3/2:ℝ))
  have hF : Continuous F := continuous_id.div_const _
  have hI : IntegrableOn F (Ioc 0 m) := hF.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hPos : ∀ z∈Ioc (0:ℝ) m,0≤F z := by intro z hz;unfold F;exact div_nonneg hz.1.le (by positivity)
  have hb : (∫ z in Ioc (0:ℝ) m,F z)=lowerExteriorMass r := by
    rw [←intervalIntegral.integral_of_le hm.le]
    unfold F lowerExteriorMass
    rw [intervalIntegral.integral_div,integral_id]
    have hS : m^2=min 1 r := by
      unfold m
      by_cases h:√r≤1
      · rw [min_eq_right h,sq_sqrt hr.le,min_eq_right]
        have hpow := pow_le_pow_left₀ (sqrt_nonneg r) h 2
        rw [sq_sqrt hr.le] at hpow
        simpa using hpow
      · rw [min_eq_left (le_of_not_ge h),min_eq_left]
        · norm_num
        · nlinarith [sq_sqrt hr.le,sqrt_nonneg r]
    rw [hS]
    ring
  unfold exteriorReleaseFlux
  rw [←hb,ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz;exact hPos z hz)]
  calc
    _ ≤ ∫⁻ z in Ioc (0:ℝ) m,ENNReal.ofReal (releaseGaussian h (z+d))*ENNReal.ofReal (rayDensity z r) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro z hz
      have hG := releaseGaussian_source_lower hh hh1 hz.1.le (hz.2.trans (min_le_left _ _)) hd hd1
      have hR := rayDensity_source_lower hr hz.1.le (hz.2.trans (min_le_right _ _))
      have h := mul_le_mul hG hR (div_nonneg hz.1.le (by positivity : 0≤8*r^(3/2:ℝ))) (releaseGaussian_nonneg _ _)
      rw [←ENNReal.ofReal_mul (releaseGaussian_nonneg _ _)]
      apply ENNReal.ofReal_le_ofReal
      unfold F
      apply le_trans _ h
      ring_nf
      exact le_rfl
    _ ≤ _ := by
      apply lintegral_mono' (Measure.restrict_mono (show Ioc (0:ℝ) m⊆Ioi 0 from fun _ hz=>hz.1) le_rfl) le_rfl

lemma lowerExteriorMass_nonneg {r:ℝ} (hr:0<r) : 0≤lowerExteriorMass r := by unfold lowerExteriorMass;positivity

lemma actual_label_attempt_ext_lower {h r:ℝ} (hh:1/2≤h) (hh1:h≤1) (hr:0<r) (i j:Bool) :
    ENNReal.ofReal (lowerExteriorMass r)≤pairLabelAttempt i j h r := by
  have hb:0<pairWidth := by norm_num [pairWidth]
  unfold pairLabelAttempt
  split_ifs
  · unfold pairStay
    rw [releaseRightFlux_split pair_points_order,sub_self,Real.coe_toNNReal _ (by linarith)]
    exact (actual_exterior_flux_lower hh hh1 hr (by norm_num) hb.le).trans le_self_add
  · unfold pairCross
    rw [releaseLeftFlux_split pair_points_order,pair_points_distance,Real.coe_toNNReal _ (by linarith)]
    exact (actual_exterior_flux_lower hh hh1 hr hb.le le_rfl).trans le_self_add

lemma actual_newest_label_lower (ω:RenewalSample) (side:Bool) {r:ℝ} (hr:0<r) :
    ENNReal.ofReal (lowerExteriorMass r/2)≤actualPairOneReleaseOutput ω 0 side r := by
  let E := Ioo (1/2:ℝ) 1
  have hE : E⊆Ioo (0:ℝ) 1 := by intro z hz;exact ⟨by linarith [hz.1],hz.2⟩
  unfold actualPairOneReleaseOutput
  calc
    _=∫⁻ h in E,ENNReal.ofReal (lowerExteriorMass r) := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,←ENNReal.ofReal_mul (lowerExteriorMass_nonneg hr)]
      congr 1;ring
    _≤∫⁻ h in E,pairLabelAttempt side false h r*pairLabelSteady ω false 0 h+
      pairLabelAttempt side true h r*pairLabelSteady ω true 0 h := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro h hh
      have hL := actual_label_attempt_ext_lower hh.1.le hh.2.le hr side false
      have hR := actual_label_attempt_ext_lower hh.1.le hh.2.le hr side true
      have hW := (actual_pair_label_sum_cap ω 0 (hE hh)).1
      calc
        _≤ENNReal.ofReal (lowerExteriorMass r)*
            (pairLabelSteady ω false 0 h+pairLabelSteady ω true 0 h) := by
          simpa using mul_le_mul_right hW (ENNReal.ofReal (lowerExteriorMass r))
        _≤_ := by rw [mul_add];exact add_le_add (mul_le_mul_left hL _) (mul_le_mul_left hR _)
    _≤_ := lintegral_mono' (Measure.restrict_mono hE le_rfl) le_rfl

lemma actual_closed_label_lower (ω:RenewalSample) (side:Bool) {r:ℝ} (hr:r∈actualPairClosedAge ω 0) :
    ENNReal.ofReal (lowerExteriorMass r/2)≤actualPairClosedOutput ω 0 side r := by
  unfold actualPairClosedOutput
  rw [if_pos hr]
  apply (actual_newest_label_lower ω side hr.1).trans
  apply le_trans _ le_add_self
  simpa [actualPairReceivedAge] using le_tsum (fun k:ℕ=>actualPairOneReleaseOutput ω (0-(k:ℤ)) side
    (actualPairReceivedAge ω (0-(k:ℤ)) 0 r)) 0

lemma lowerExteriorMass_at_least {r:ℝ} (hr:0<r) (hr25:r≤25) : (1/100000:ℝ)≤lowerExteriorMass r/2 := by
  have hR:r^(3/2:ℝ)=r*√r:=by
    calc
      _=r^((1:ℝ)+1/2):=by congr 1;norm_num
      _=r^(1:ℝ)*r^(1/2:ℝ):=Real.rpow_add hr _ _
      _=_:=by rw [Real.rpow_one,←sqrt_eq_rpow]
  unfold lowerExteriorMass
  rw [hR]
  by_cases h:r≤1
  · rw [min_eq_right h]
    have hs : √r≤1 := by simpa using sqrt_le_sqrt h
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hs hr.le]
  · rw [min_eq_left (le_of_not_ge h)]
    have hs : √r≤5 := (sqrt_le_left (by norm_num)).2 (by norm_num;exact hr25)
    have hrS : r*√r≤125 := by nlinarith [mul_le_mul hr25 hs (sqrt_nonneg r) (by norm_num : (0:ℝ)≤25)]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply (le_div_iff₀ (by positivity)).2
    linarith

end Caloric.Actual
