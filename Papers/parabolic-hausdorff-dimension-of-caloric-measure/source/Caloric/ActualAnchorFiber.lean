import Caloric.ActualAnchorTimeSupport
import Caloric.ActualPotentialStop
import Mathlib.Analysis.Real.Pi.Bounds

/-! Draft physical heat potential of the constructed deterministic
time measure on a single spatial fiber. All scales refer to the
paper's genuine parabolic metric. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Real Filter MeasureTheory Metric

def anchorFiber (t : ℝ) : SpaceTime 1 := (0,timeMake t)

theorem anchorFiber_continuous : Continuous anchorFiber :=
  continuous_const.prodMk continuous_timeMake

def anchorFiberMeasure (σ : Measure ℝ) : Measure (SpaceTime 1) :=
  Measure.map anchorFiber σ

theorem anchorFiber_prob (σ : Measure ℝ) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (anchorFiberMeasure σ) :=
  (Measure.isProbabilityMeasure_map_iff anchorFiber_continuous.measurable.aemeasurable).mpr inferInstance

theorem anchorFiber_growth (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hσ : ∀ l v : ℝ,0<v→v≤1→(σ (Icc l (l+v))).toReal≤6*v^(3/4:ℝ)) :
    uniformMassGrowth (anchorFiberMeasure σ) (3/2) 12 (1/2) := by
  intro z r hr hr1
  have hsub : anchorFiber ⁻¹' ball z r⊆Icc (timeValue z.2-r^2) (timeValue z.2+r^2) := by
    intro t ht
    change dist (anchorFiber t) z<r at ht
    rw [parabolic_dist] at ht
    have hT := (le_max_right _ _).trans_lt ht
    change √|t-timeValue z.2|<r at hT
    have hS := Real.sq_sqrt (abs_nonneg (t-timeValue z.2))
    have hab : |t-timeValue z.2|≤r^2 := by nlinarith [sqrt_nonneg |t-timeValue z.2|]
    exact ⟨by linarith [(abs_le.mp hab).1],by linarith [(abs_le.mp hab).2]⟩
  have hv : 0<2*r^2 := by positivity
  have hv1 : 2*r^2≤1 := by nlinarith
  have hm := hσ (timeValue z.2-r^2) (2*r^2) hv hv1
  rw [show timeValue z.2-r^2+2*r^2=timeValue z.2+r^2 by ring] at hm
  have hPow : (2*r^2)^(3/4:ℝ)≤2*r^(3/2:ℝ) := by
    have h2 : (2:ℝ)^(3/4:ℝ)≤2 := by
      calc
        _≤(2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _=_ := rpow_one _
    have he : (r^2)^(3/4:ℝ)=r^(3/2:ℝ) := by
      rw [←rpow_natCast r 2,←rpow_mul hr.le]
      congr 1;norm_num
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (by positivity),he]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  unfold anchorFiberMeasure
  rw [Measure.map_apply anchorFiber_continuous.measurable measurableSet_ball]
  apply (measure_mono hsub).trans
  rw [←ENNReal.ofReal_toReal (measure_ne_top σ _),←(show ENNReal.ofReal 12=(12:ℝ≥0∞) by norm_num),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤12)]
  exact ENNReal.ofReal_le_ofReal (hm.trans (by linarith [mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤6)]))

theorem heatDecayConstant_one_le_two : heatDecayConstant 1≤2 := by
  unfold heatDecayConstant heatConstant gaussianPolynomialConstant
  norm_num
  have hp : 2≤√(4*π) := by
    have hh := sq_sqrt (by positivity : 0≤4*π)
    nlinarith [Real.pi_gt_three,sqrt_nonneg (4*π)]
  have h := (div_le_iff₀ (sqrt_pos.2 (by positivity : 0<4*π))).mpr
    (show (4:ℝ)≤2*√(4*π) by linarith)
  have he : √((4:ℝ)*π)=2*√π := by rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ))]; norm_num
  rw [he] at h
  simpa [div_eq_mul_inv,mul_comm] using h

theorem anchorFiber_potential_upper (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hσ : ∀ l v : ℝ,0<v→v≤1→(σ (Icc l (l+v))).toReal≤6*v^(3/4:ℝ)) :
    ∀ z,actualPotentialReal (anchorFiberMeasure σ) z≤257 := by
  let ν := anchorFiberMeasure σ
  letI : IsProbabilityMeasure ν := anchorFiber_prob σ
  have hG := anchorFiber_growth σ hσ
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform ν (by norm_num : (1:ℝ)<3/2)
    (by norm_num : (12:ℝ≥0∞)≠⊤) (by norm_num : (0:ℝ)<1/2) hG
  intro z
  let r : ℝ := 1/2
  let g (w : SpaceTime 1) := ENNReal.ofReal (heatSourceKernel z w)
  have hLocal := heatSource_local_bound ν (by norm_num : (1:ℝ)<3/2) hG z
    (r:=r) (by norm_num [r]) (by norm_num [r])
  norm_num only [Nat.cast_one] at hLocal
  have hS : (1/2:ℝ)^(1/2:ℝ)≤3/4 := by
    rw [←sqrt_eq_rpow]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤1/2),sqrt_nonneg (1/2:ℝ)]
  have hD : ENNReal.ofReal (heatDecayConstant 1)≤2 := by
    simpa using ENNReal.ofReal_le_ofReal heatDecayConstant_one_le_two
  have hE : ENNReal.ofReal ((2:ℝ)^1*r^((3/2:ℝ)-(1:ℝ)))≤2 := by
    rw [pow_one]
    unfold r
    norm_num only [show (3/2:ℝ)-1=1/2 by norm_num]
    exact (by norm_num : ENNReal.ofReal 2=(2:ℝ≥0∞)) ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hInv : (1-ENNReal.ofReal ((1/2:ℝ)^((3/2:ℝ)-(1:ℝ))))⁻¹≤4 := by
    rw [show (3/2:ℝ)-1=1/2 from by norm_num]
    have hFrac : ENNReal.ofReal ((1/2:ℝ)^(1/2:ℝ))≤3/4 := by
      simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)] using ENNReal.ofReal_le_ofReal hS
    have hden : (1/4:ℝ≥0∞)≤1-ENNReal.ofReal ((1/2:ℝ)^(1/2:ℝ)) := by
      calc
        _=1-3/4 := by
          rw [←(show ENNReal.ofReal (1/4:ℝ)=(1/4:ℝ≥0∞) by norm_num [ENNReal.ofReal_div_of_pos]),←(show ENNReal.ofReal (3/4:ℝ)=(3/4:ℝ≥0∞) by norm_num [ENNReal.ofReal_div_of_pos]),←ENNReal.ofReal_one,←ENNReal.ofReal_sub 1 (by norm_num)]
          congr 1 <;> norm_num
        _≤_ := tsub_le_tsub_left hFrac _
    exact (ENNReal.inv_le_inv.mpr hden).trans_eq (by norm_num)
  norm_num [r] at hE hInv
  have hL : (∫⁻ w in ball z r,g w ∂ν)≤192 := by
    apply hLocal.trans
    calc
      _≤(12*2*2:ℝ≥0∞)*4 := by gcongr <;> first | assumption | simpa using hE
      _=_ := by norm_num
  have hFar : (∫⁻ w in (ball z r)ᶜ,g w ∂ν)≤4 := by
    have hA : ∀ᵐ w ∂ν.restrict (ball z r)ᶜ,g w≤4 := by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
      have hd : r≤dist w z := le_of_not_gt hw
      have h := heatSource_far_bound (n:=1) (by norm_num [r] : 0<r) hd
      norm_num [r] at h
      have hb : heatSourceKernel z w≤4 := by linarith [heatDecayConstant_one_le_two]
      exact (by norm_num : ENNReal.ofReal 4=(4:ℝ≥0∞)) ▸ ENNReal.ofReal_le_ofReal hb
    calc
      _≤∫⁻ w in (ball z r)ᶜ,(4:ℝ≥0∞) ∂ν := lintegral_mono_ae hA
      _≤4 := by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
        have hm : ν (ball z r)ᶜ≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
        calc
          (4:ℝ≥0∞)*ν (ball z r)ᶜ≤4*1 := by gcongr
          _=_ := mul_one _
  have hFull : (∫⁻ w,g w ∂ν)≤196 := by
    rw [←lintegral_add_compl g measurableSet_ball]
    exact (add_le_add hL hFar).trans_eq (by norm_num)
  have h := ofReal_integral_eq_lintegral_ofReal (hI z).1 (ae_of_all _ (heatSourceKernel_nonneg z))
  have hh := ENNReal.toReal_mono (by norm_num : (196:ℝ≥0∞)≠⊤) (h.trans_le hFull)
  have hU := (hI z).2.1
  change (ENNReal.ofReal (actualPotentialReal ν z)).toReal ≤ 196 at hh
  rw [ENNReal.toReal_ofReal hU] at hh
  exact hh.trans (by norm_num : (196:ℝ)≤257)

end Caloric.Actual
