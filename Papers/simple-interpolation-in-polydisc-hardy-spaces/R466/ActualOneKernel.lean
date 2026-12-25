import R466.ActualKernelTails
namespace R466
open Set Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def diskRatio (z w:ℂ):ℝ:=‖(↑((1-‖z‖^2):ℝ):ℂ)/(1-(starRingEnd ℂ) z*w)‖
def hardyKernelAmplitude (q:ℝ) (z:ℂ) (ξ:Torus1):ℝ≥0∞:=(ENNReal.ofReal (diskRatio z (circlePoint ξ)))^q
def bergmanKernelAmplitude (q:ℝ) (z:ℂ) (w:ℂ):ℝ≥0∞:=
  (ball (0:ℂ) 1).indicator (fun w=>(ENNReal.ofReal (diskRatio z w))^(2*q)) w

theorem diskRatio_bound (z w:ℂ) (hz:‖z‖<1) {t:ℝ} (ht:0≤t)
    (hd:(1-‖z‖+t)/2≤‖1-(starRingEnd ℂ) z*w‖):
    diskRatio z w≤4*((1-‖z‖)/(1-‖z‖+t)) := by
  have hp:0<1-‖z‖+t:=by linarith
  have hdpos:0<‖1-(starRingEnd ℂ) z*w‖:=by linarith
  have hnum:0≤1-‖z‖^2:=by nlinarith [norm_nonneg z]
  unfold diskRatio
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnum]
  apply (div_le_iff₀ hdpos).mpr
  have H1:0≤4*((1-‖z‖)/(1-‖z‖+t)):=mul_nonneg (by norm_num) (div_nonneg (by linarith) hp.le)
  calc
    _≤2*(1-‖z‖):=by nlinarith [sq_nonneg (1-‖z‖)]
    _=4*((1-‖z‖)/(1-‖z‖+t))*((1-‖z‖+t)/2):=by field_simp;ring
    _≤_:=mul_le_mul_of_nonneg_left hd H1

theorem diskRatio_global_bound (z w:ℂ) (hz:‖z‖<1) {t:ℝ} (ht:0≤t)
    (hd:(1-‖z‖+t)/2≤‖1-(starRingEnd ℂ) z*w‖):diskRatio z w≤4:=by
  have hp:0<1-‖z‖+t:=by linarith
  have H:(1-‖z‖)/(1-‖z‖+t)≤1:=(div_le_iff₀ hp).mpr (by linarith)
  exact (diskRatio_bound z w hz ht hd).trans (by linarith)

theorem diskRatio_dyadic_bound (z w:ℂ) (hz:‖z‖<1) {t:ℝ} (ht:0≤t)
    (hd:(1-‖z‖+t)/2≤‖1-(starRingEnd ℂ) z*w‖)
    (k:ℕ) (hk:(2:ℝ)^k*(1-‖z‖)<t):diskRatio z w≤4/(2:ℝ)^k := by
  have hp:0<1-‖z‖+t:=by linarith
  have H:(1-‖z‖)/(1-‖z‖+t)≤1/(2:ℝ)^k:=
    (div_le_div_iff₀ hp (by positivity)).mpr (by linarith)
  exact (diskRatio_bound z w hz ht hd).trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left H (show (0:ℝ)≤4 by norm_num))

theorem dyadic_power_ident (p:ℝ) (hp:0≤p) (k:ℕ):
    (ENNReal.ofReal (4/(2:ℝ)^k))^p=(ENNReal.ofReal 4)^p*((2:ℝ≥0∞)^(-p))^k := by
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.div_rpow_of_nonneg _ _ hp,ENNReal.rpow_neg,div_eq_mul_inv]
  congr 1
  have he:ENNReal.ofReal 2=(2:ℝ≥0∞):=by norm_num
  rw [he,show ((2:ℝ≥0∞)^k)^p=((2:ℝ≥0∞)^p)^k by
    rw [←ENNReal.rpow_natCast _ k,←ENNReal.rpow_mul,mul_comm (↑k:ℝ),ENNReal.rpow_mul,ENNReal.rpow_natCast],←ENNReal.inv_pow]

theorem hardyAmplitude_cap (q:ℝ) (hq:0≤q) (z:ℂ) (hz:‖z‖<1) (ξ:Torus1):
    hardyKernelAmplitude q z ξ≤(ENNReal.ofReal 4)^q := by
  obtain ⟨θ,hθ⟩:=circle_angle_exists z
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (diskRatio_global_bound z _ hz dist_nonneg (hardy_denominator z hz θ ξ hθ))) hq

theorem hardyAmplitude_tail (q:ℝ) (hq:0≤q) (z:ℂ) (hz:‖z‖<1) (θ:Torus1)
    (hθ:z=(↑‖z‖:ℂ)*circlePoint θ) (k:ℕ) (ξ:Torus1)
    (hk:(2:ℝ)^k*(1-‖z‖)<dist ξ θ):
    hardyKernelAmplitude q z ξ≤(ENNReal.ofReal 4)^q*((2:ℝ≥0∞)^(-q))^k := by
  rw [←dyadic_power_ident q hq k]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (diskRatio_dyadic_bound z _ hz dist_nonneg (hardy_denominator z hz θ ξ hθ) k hk)) hq

theorem bergmanAmplitude_cap (q:ℝ) (hq:0≤q) (z:ℂ) (hz:‖z‖<1) (w:ℂ):
    bergmanKernelAmplitude q z w≤(ENNReal.ofReal 4)^(2*q) := by
  by_cases hw:w∈ball (0:ℂ) 1
  · rw [bergmanKernelAmplitude,indicator_of_mem hw]
    have hw':‖w‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (diskRatio_global_bound z w hz dist_nonneg (bergman_denominator z w hz hw'))) (by linarith)
  · simp [bergmanKernelAmplitude,indicator_of_notMem hw]

theorem bergmanAmplitude_tail (q:ℝ) (hq:0≤q) (z:ℂ) (hz:‖z‖<1) (k:ℕ) (w:ℂ)
    (hk:(2:ℝ)^k*(1-‖z‖)<dist w z):
    bergmanKernelAmplitude q z w≤(ENNReal.ofReal 4)^(2*q)*((2:ℝ≥0∞)^(-(2*q)))^k := by
  rw [←dyadic_power_ident (2*q) (by linarith) k]
  by_cases hw:w∈ball (0:ℂ) 1
  · rw [bergmanKernelAmplitude,indicator_of_mem hw]
    have hw':‖w‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (diskRatio_dyadic_bound z w hz dist_nonneg (bergman_denominator z w hz hw') k hk)) (by linarith)
  · simp [bergmanKernelAmplitude,indicator_of_notMem hw]

theorem circle_dyadic_volume (θ:Torus1) (h:ℝ) (hh:0<h) (k:ℕ):
    volume (closedBall θ ((2:ℝ)^k*h))≤ENNReal.ofReal (2*h)*(2:ℝ≥0∞)^k := by
  rw [circle_volume]
  apply (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
  rw [show 2*((2:ℝ)^k*h)=(2*h)*(2:ℝ)^k by ring,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem area_dyadic_volume (z:ℂ) (h:ℝ) (hh:0<h) (k:ℕ):
    areaMeasure (closedBall z ((2:ℝ)^k*h))≤ENNReal.ofReal (h^2)*(4:ℝ≥0∞)^k := by
  rw [area_volume z _ (by positivity)]
  rw [show ((2:ℝ)^k*h)^2=h^2*(4:ℝ)^k by rw [mul_pow,←pow_mul,mul_comm k, pow_mul];norm_num;ring,
    ENNReal.ofReal_mul (sq_nonneg h),ENNReal.ofReal_pow (p:=4) (by norm_num)]
  norm_num

theorem hardy_one_kernel_integral (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (θ:Torus1)
    (hθ:z=(↑‖z‖:ℂ)*circlePoint θ):
    (∫⁻ ξ,hardyKernelAmplitude q z ξ)≤
      (ENNReal.ofReal 4)^q*ENNReal.ofReal (2*(1-‖z‖))+
      (ENNReal.ofReal 4)^q*ENNReal.ofReal (2*(1-‖z‖))*2*(1-2*(2:ℝ≥0∞)^(-q))⁻¹ :=
  dyadic_kernel_integral volume θ (1-‖z‖) (by linarith) _ _ 2 _ _
    (circle_dyadic_volume θ _ (by linarith))
    (hardyAmplitude_tail q (by linarith) z hz θ hθ)
    (hardyAmplitude_cap q (by linarith) z hz)

theorem hardy_one_kernel_tail (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (θ:Torus1)
    (hθ:z=(↑‖z‖:ℂ)*circlePoint θ) (N:ℕ):
    (∫⁻ ξ in (closedBall θ ((2:ℝ)^N*(1-‖z‖)))ᶜ,hardyKernelAmplitude q z ξ)≤
      (ENNReal.ofReal 4)^q*ENNReal.ofReal (2*(1-‖z‖))*2*(2*(2:ℝ≥0∞)^(-q))^N*(1-2*(2:ℝ≥0∞)^(-q))⁻¹ :=
  dyadic_kernel_tail volume θ (1-‖z‖) (by linarith) _ _ 2 _ _
    (circle_dyadic_volume θ _ (by linarith))
    (hardyAmplitude_tail q (by linarith) z hz θ hθ) N

theorem bergman_one_kernel_integral (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1):
    (∫⁻ w,bergmanKernelAmplitude q z w ∂areaMeasure)≤
      (ENNReal.ofReal 4)^(2*q)*ENNReal.ofReal ((1-‖z‖)^2)+
      (ENNReal.ofReal 4)^(2*q)*ENNReal.ofReal ((1-‖z‖)^2)*4*(1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹ :=
  dyadic_kernel_integral areaMeasure z (1-‖z‖) (by linarith) _ _ 4 _ _
    (area_dyadic_volume z _ (by linarith))
    (bergmanAmplitude_tail q (by linarith) z hz)
    (bergmanAmplitude_cap q (by linarith) z hz)

theorem bergman_one_kernel_tail (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (N:ℕ):
    (∫⁻ w in (closedBall z ((2:ℝ)^N*(1-‖z‖)))ᶜ,bergmanKernelAmplitude q z w ∂areaMeasure)≤
      (ENNReal.ofReal 4)^(2*q)*ENNReal.ofReal ((1-‖z‖)^2)*4*(4*(2:ℝ≥0∞)^(-(2*q)))^N*(1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹ :=
  dyadic_kernel_tail areaMeasure z (1-‖z‖) (by linarith) _ _ 4 _ _
    (area_dyadic_volume z _ (by linarith))
    (bergmanAmplitude_tail q (by linarith) z hz) N
end
end R466
