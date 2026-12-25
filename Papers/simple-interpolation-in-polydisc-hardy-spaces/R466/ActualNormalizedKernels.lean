import R466.ActualProduct
import R466.ActualPacking
namespace R466
open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def oneNormalizedKernel (z w:ℂ):ℂ:= (↑((1-‖z‖^2):ℝ):ℂ)/(1-(starRingEnd ℂ) z*w)

theorem oneNormalizedKernel_measurable (z:ℂ):Measurable (oneNormalizedKernel z):=by
  unfold oneNormalizedKernel
  exact measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))

theorem circlePoint_continuous:Continuous circlePoint:=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

def hardyNormalizedKernel {d:ℕ} (z:Fin d→ℂ) (ξ:Fin d→Torus1):ℂ:=
  ∏ j,oneNormalizedKernel (z j) (circlePoint (ξ j))

def bergmanNormalizedKernel {d:ℕ} (z:Fin d→ℂ) (w:Fin d→ℂ):ℂ:=
  ∏ j,(ball (0:ℂ) 1).indicator (fun w=>(oneNormalizedKernel (z j) w)^2) (w j)

theorem hardyNormalizedKernel_measurable {d:ℕ} (z:Fin d→ℂ):Measurable (hardyNormalizedKernel z):=
  Finset.measurable_prod _ (fun j _=>(oneNormalizedKernel_measurable (z j)).comp
    (circlePoint_continuous.measurable.comp (measurable_pi_apply j)))

theorem bergmanNormalizedKernel_measurable {d:ℕ} (z:Fin d→ℂ):Measurable (bergmanNormalizedKernel z):=
  Finset.measurable_prod _ (fun j _=>(((oneNormalizedKernel_measurable (z j)).pow_const 2).indicator measurableSet_ball).comp (measurable_pi_apply j))

theorem ennreal_power_norm_prod {ι:Type*} [Fintype ι] (f:ι→ℂ) {q:ℝ} (hq:0≤q):
    ENNReal.ofReal (‖∏ j,f j‖^q)=∏ j,(ENNReal.ofReal ‖f j‖)^q := by
  rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,norm_prod]
  classical
  have h:∀ s:Finset ι, (ENNReal.ofReal (∏ j∈s,‖f j‖))^q=∏ j∈s,(ENNReal.ofReal ‖f j‖)^q:=by
    intro s
    induction s using Finset.induction_on with
    | empty=>simp
    | insert j s hj ih=>
      rw [Finset.prod_insert hj,Finset.prod_insert hj,ENNReal.ofReal_mul (norm_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ hq,ih]
  exact h _

theorem hardyKernel_product {d:ℕ} (q:ℝ) (hq:0≤q) (z:Fin d→ℂ) (ξ:Fin d→Torus1):
    ENNReal.ofReal (‖hardyNormalizedKernel z ξ‖^q)=∏ j,hardyKernelAmplitude q (z j) (ξ j):=
  ennreal_power_norm_prod _ hq

theorem bergmanKernel_product {d:ℕ} (q:ℝ) (hq:0<q) (z w:Fin d→ℂ):
    ENNReal.ofReal (‖bergmanNormalizedKernel z w‖^q)=∏ j,bergmanKernelAmplitude q (z j) (w j):=by
  rw [bergmanNormalizedKernel,ennreal_power_norm_prod _ hq.le]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hw:w j∈ball (0:ℂ) 1
  · rw [bergmanKernelAmplitude,indicator_of_mem hw,indicator_of_mem hw,norm_pow,ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num [oneNormalizedKernel,diskRatio]
  · simp [bergmanKernelAmplitude,indicator_of_notMem hw,ENNReal.zero_rpow_of_pos hq]

theorem hardyKernelAmplitude_measurable (q:ℝ) (z:ℂ):Measurable (hardyKernelAmplitude q z):=
  (((oneNormalizedKernel_measurable z).comp circlePoint_continuous.measurable).norm.ennreal_ofReal).pow_const q

theorem bergmanKernelAmplitude_measurable (q:ℝ) (z:ℂ):Measurable (bergmanKernelAmplitude q z):=
  ((oneNormalizedKernel_measurable z).norm.ennreal_ofReal.pow_const _).indicator measurableSet_ball

def oneWeight (z:ℂ):ℝ:=1-‖z‖^2
theorem oneWeight_pos (z:ℂ) (hz:‖z‖<1):0<oneWeight z:=by unfold oneWeight;nlinarith [norm_nonneg z]
theorem oneWeight_ge_height (z:ℂ) (hz:‖z‖<1):1-‖z‖≤oneWeight z:=by
  unfold oneWeight
  nlinarith [mul_nonneg (norm_nonneg z) (show 0≤1-‖z‖ from by linarith)]

/-- True geometric decay coefficient: q>1 is essential. -/
theorem hardy_tail_ratio (q:ℝ) (hq:1<q):(2:ℝ≥0∞)*(2:ℝ≥0∞)^(-q)<1 := by
  rw [show (2:ℝ≥0∞)*(2:ℝ≥0∞)^(-q)=(2:ℝ≥0∞)^(1+(-q)) by rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num),ENNReal.rpow_one]]
  have H:=ENNReal.rpow_lt_rpow_of_exponent_lt (x:=(2:ℝ≥0∞)) (by norm_num) (by norm_num)
    (show 1+(-q)<0 by linarith)
  simpa using H

theorem bergman_tail_ratio (q:ℝ) (hq:1<q):(4:ℝ≥0∞)*(2:ℝ≥0∞)^(-(2*q))<1 := by
  rw [show (4:ℝ≥0∞)=(2:ℝ≥0∞)^(2:ℝ) by rw [show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast];norm_num,
    ←ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  have H:=ENNReal.rpow_lt_rpow_of_exponent_lt (x:=(2:ℝ≥0∞)) (by norm_num) (by norm_num)
    (show 2+(-(2*q))<0 by linarith)
  simpa using H

def hardyC (q:ℝ):ℝ≥0∞:= (ENNReal.ofReal 4)^q*2*(1+2*(1-2*(2:ℝ≥0∞)^(-q))⁻¹)
def bergmanC (q:ℝ):ℝ≥0∞:= (ENNReal.ofReal 4)^(2*q)*(1+4*(1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹)
theorem hardyC_finite (q:ℝ) (hq:1<q):hardyC q≠∞:=by
  have hi: (1-2*(2:ℝ≥0∞)^(-q))⁻¹≠∞:=ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr (hardy_tail_ratio q hq)))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)) (by norm_num))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) hi⟩)

theorem bergmanC_finite (q:ℝ) (hq:1<q):bergmanC q≠∞:=by
  have hi: (1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹≠∞:=ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr (bergman_tail_ratio q hq)))
  exact ENNReal.mul_ne_top
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) hi⟩)

theorem hardy_one_mass (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1):
    (∫⁻ ξ,hardyKernelAmplitude q z ξ)≤hardyC q*ENNReal.ofReal (oneWeight z) := by
  obtain ⟨θ,hθ⟩:=circle_angle_exists z
  have H:=hardy_one_kernel_integral q hq z hz θ hθ
  calc
    _≤_:=H
    _=hardyC q*ENNReal.ofReal (1-‖z‖):=by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),show ENNReal.ofReal 2=2 by norm_num]
      unfold hardyC
      rw [mul_add,mul_one,add_mul]
      ac_rfl
    _≤_:=mul_le_mul_left' (ENNReal.ofReal_le_ofReal (oneWeight_ge_height z hz)) _

theorem hardy_one_tail (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (θ:Torus1)
    (hθ:z=(↑‖z‖:ℂ)*circlePoint θ) (N:ℕ):
    (∫⁻ ξ in (closedBall θ ((2:ℝ)^N*(1-‖z‖)))ᶜ,hardyKernelAmplitude q z ξ)≤
      hardyC q*(2*(2:ℝ≥0∞)^(-q))^N*ENNReal.ofReal (oneWeight z):=by
  have H:=hardy_one_kernel_tail q hq z hz θ hθ N
  calc
    _≤_:=H
    _=((ENNReal.ofReal 4)^q*2*(2*(1-2*(2:ℝ≥0∞)^(-q))⁻¹))*(2*(2:ℝ≥0∞)^(-q))^N*ENNReal.ofReal (1-‖z‖):=by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),show ENNReal.ofReal 2=2 by norm_num]
      ac_rfl
    _≤_:=by
      apply mul_le_mul'
      · apply mul_le_mul_right'
        unfold hardyC
        exact mul_le_mul_left' le_add_self _
      · exact ENNReal.ofReal_le_ofReal (oneWeight_ge_height z hz)

theorem bergman_one_mass (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1):
    (∫⁻ w,bergmanKernelAmplitude q z w ∂areaMeasure)≤bergmanC q*ENNReal.ofReal ((oneWeight z)^2):=by
  calc
    _≤_:=bergman_one_kernel_integral q hq z hz
    _=bergmanC q*ENNReal.ofReal ((1-‖z‖)^2):=by unfold bergmanC;rw [mul_add,mul_one,add_mul];ac_rfl
    _≤_:=mul_le_mul_left' (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by linarith) (oneWeight_pos z hz).le).mpr (oneWeight_ge_height z hz))) _

theorem bergman_one_tail (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (N:ℕ):
    (∫⁻ w in (closedBall z ((2:ℝ)^N*(1-‖z‖)))ᶜ,bergmanKernelAmplitude q z w ∂areaMeasure)≤
      bergmanC q*(4*(2:ℝ≥0∞)^(-(2*q)))^N*ENNReal.ofReal ((oneWeight z)^2):=by
  calc
    _≤_:=bergman_one_kernel_tail q hq z hz N
    _=((ENNReal.ofReal 4)^(2*q)*(4*(1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹))*(4*(2:ℝ≥0∞)^(-(2*q)))^N*ENNReal.ofReal ((1-‖z‖)^2):=by ac_rfl
    _≤_:=by
      apply mul_le_mul'
      · apply mul_le_mul_right'
        unfold bergmanC
        exact mul_le_mul_left' le_add_self _
      · exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by linarith) (oneWeight_pos z hz).le).mpr (oneWeight_ge_height z hz))
end
end R466
