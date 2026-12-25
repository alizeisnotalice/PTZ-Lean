import R248.ActualIntervalBoundary

/-! True near-boundary lower weight and exact reflection. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

def nearWeightConstant:ℝ:=Real.exp (-1)/(2*Real.sqrt Real.pi)
theorem nearWeightConstant_pos:0 < nearWeightConstant:=by unfold nearWeightConstant;positivity

theorem intervalW_near_lower {t x:ℝ} (ht:0<t) (ht1:t≤1)
    (hxlo:-1-Real.sqrt t≤x) (hxhi:x≤1+Real.sqrt t):
    nearWeightConstant≤ intervalW t x:=by
  let s:=Real.sqrt t
  have hs:0<s:=Real.sqrt_pos.mpr ht
  have hs1:s≤1:=by simpa [s] using Real.sqrt_le_sqrt ht1
  have hsq:s^2=t:=Real.sq_sqrt ht.le
  let u:=max (-1+s) (min 1 x)
  have hu:u≤1:=max_le (by linarith) (min_le_left _ _)
  have hul:-1+s≤u:=le_max_left _ _
  have hux:u-x≤2*s:=by
    dsimp [u]
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith
    · linarith [min_le_right (1:ℝ) x]
  have hxu:x-u≤s:=by
    have H:min (1:ℝ) x≤u:=le_max_right _ _
    have HH : x-s ≤ min (1:ℝ) x:=le_min (by linarith) (by linarith)
    linarith
  have hsub : Icc (u-s) u⊆intervalI:=fun y hy=>⟨by linarith [hy.1],hy.2.trans hu⟩
  have hlow : ∀ y ∈ Icc (u-s) u,Real.exp (-1)≤rawGaussian t x y:=by
    intro y hy
    have hd:|x-y|≤2*s:=abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have hd2:(x-y)^2≤4*t:=by
      rw [←sq_abs (x-y)]
      calc
        _≤(2*s)^2:=pow_le_pow_left₀ (abs_nonneg _) hd _
        _=4*t:=by rw [mul_pow,hsq];norm_num
    unfold rawGaussian
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0<4*t)).mpr
    linarith
  have hI:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  have hM : s*Real.exp (-1) ≤ postMoment t 0 x:=by
    unfold postMoment
    simp only [pow_zero,one_mul]
    calc
      _=(∫ _ in Icc (u-s) u,Real.exp (-1)):=by
        rw [integral_const,Measure.real,Measure.restrict_apply_univ,volume_Icc,
          show u-(u-s)=s by ring,ENNReal.toReal_ofReal hs.le,smul_eq_mul]
      _≤∫ y in Icc (u-s) u,rawGaussian t x y:=by
        apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne (by exact enorm_ne_top))
          (hI.mono_set hsub) measurableSet_Icc hlow
      _≤_:=setIntegral_mono_set hI (Eventually.of_forall fun y=>(rawGaussian_pos t x y).le) (Eventually.of_forall hsub)
  unfold intervalW
  apply le_trans _ (mul_le_mul_of_nonneg_left hM (intervalPref_pos ht).le)
  unfold nearWeightConstant
  rw [intervalPref_sqrt ht]
  apply le_of_eq
  dsimp [s]
  field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  ring

theorem interval_reflect_integral (h:ℝ→ℂ):
    ∫ y in intervalI,h y=∫ y in intervalI,h (-y):=by
  have H:=integral_neg_eq_self (intervalI.indicator h) volume
  rw [integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)] at H
  rw [←H]
  rw [←integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards with y
  have he:-y∈intervalI↔y∈intervalI:=by
    change -1≤ -y ∧ -y≤1 ↔ -1≤y ∧ y≤1
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases hy:y∈intervalI
  · simp [hy,he.mpr hy]
  · simp [hy,show -y∉intervalI from fun h=>hy (he.mp h)]

theorem interval_reflect_integral_real (h:ℝ→ℝ):
    ∫ y in intervalI,h y=∫ y in intervalI,h (-y):=by
  have H:=interval_reflect_integral (fun y=>(h y:ℂ))
  rw [integral_complex_ofReal,integral_complex_ofReal] at H
  exact Complex.ofReal_injective H

theorem intervalW_reflect (t x:ℝ):intervalW t (-x)=intervalW t x:=by
  unfold intervalW postMoment
  simp only [pow_zero,one_mul]
  rw [interval_reflect_integral_real (rawGaussian t (-x))]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold rawGaussian
  rw [show (-x-(-y))^2=(x-y)^2 by ring]

theorem intervalHeatGrad_reflect (t x:ℝ) (q:ℝ→ℂ):
    intervalHeatGrad t q (-x)= -intervalHeatGrad t (fun y=>q (-y)) x:=by
  unfold intervalHeatGrad
  rw [interval_reflect_integral (fun y=>(((y-(-x))/(2*t)*rawGaussian t (-x) y:ℝ):ℂ)*q y)]
  rw [←mul_neg,←integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold rawGaussian
  rw [show (-x-(-y))^2=(x-y)^2 by ring,show -y-(-x)= -(y-x) by ring]
  push_cast
  ring

end
end R248.Actual
