import Caloric.ActualHeatDifferentialCore
import Caloric.ActualPotentialLossBound
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! True weighted spatial Hessian, gradient and time derivative
Gaussian estimates; the zero-lag extension has zero time derivative
at every nonzero spatial point. These are the analytic inputs for the
near/far Taylor remainder in Lemma 1. Draft. -/
noncomputable section
open scoped InnerProductSpace Topology
namespace Caloric.Actual
open Set Filter Real

def heatDerivativeConstant (n j l : ℕ) := heatConstant n*gaussianPolynomialConstant (n+j+l)

theorem heatDerivativeConstant_pos (n j l : ℕ) : 0<heatDerivativeConstant n j l :=
  mul_pos (heatConstant_pos n) (zero_lt_one.trans_le (gaussianPolynomialConstant_ge_one _))

theorem normalizedHeat_derivative_decay {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t)
    (j l : ℕ) :
    heatKernel x t*(‖x‖/√t)^l/(√t)^j≤
      heatDerivativeConstant n j l/(max ‖x‖ (√t))^(n+j) := by
  have h := heatKernel_polynomial_decay x ht j l
  have hd : 0<max ‖x‖ (√t) := (sqrt_pos.mpr ht).trans_le (le_max_right _ _)
  exact (le_div_iff₀ (pow_pos hd _)).mpr (by simpa [heatDerivativeConstant,mul_comm] using h)

def heatSpatialGradient {n : ℕ} (x : Spatial n) (t : ℝ) : Spatial n :=
  if 0<t then (-heatKernel x t/(2*t)) • x else 0

theorem heatSpatialGradient_decay {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t) :
    ‖heatSpatialGradient x t‖≤
      heatDerivativeConstant n 1 1/(2*(max ‖x‖ (√t))^(n+1)) := by
  let R := max ‖x‖ (√t)
  have hR : 0<R := (sqrt_pos.mpr ht).trans_le (le_max_right _ _)
  have hs : 0<√t := sqrt_pos.mpr ht
  have hW := heatKernel_nonneg x t
  rw [heatSpatialGradient,if_pos ht,norm_smul,Real.norm_eq_abs,
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW) (by positivity))]
  have h := normalizedHeat_derivative_decay x ht 1 1
  simp only [pow_one] at h
  calc
    _=(heatKernel x t*(‖x‖/√t)/√t)/2 := by
      field_simp [hs.ne',ht.ne']
      rw [sq_sqrt ht.le];ring
    _≤(heatDerivativeConstant n 1 1/R^(n+1))/2 := div_le_div_of_nonneg_right h (by norm_num)
    _=_ := by unfold R;ring

theorem heatTime_deriv_zero_lag {n : ℕ} {x : Spatial n} (hx : x≠0) :
    HasDerivAt (fun t=>heatKernel x t) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  let B (t : ℝ) := heatTailConstant n*(√(max t 0))/‖x‖^(n+3)
  have hB : Continuous B := by unfold B;fun_prop
  have hB0 : B 0=0 := by simp [B]
  have hBlim : Tendsto B (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto B (𝓝[≠] (0:ℝ)) (𝓝 (B 0)) := hB.continuousAt.continuousWithinAt
    rwa [hB0] at hh
  apply squeeze_zero' _ _ hBlim
  · exact Eventually.of_forall (fun t=>by
      rw [slope_def_field,sub_zero,show heatKernel x 0=0 by simp [heatKernel],sub_zero]
      by_cases h:0<t
      · exact div_nonneg (heatKernel_nonneg _ _) h.le
      · simp [heatKernel,h])
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,sub_zero,show heatKernel x 0=0 by simp [heatKernel],sub_zero]
    by_cases h:0<t
    · have hx' : 0<‖x‖ := norm_pos_iff.mpr hx
      have hW := heatKernel_small_spatial_tail x hx' h le_rfl le_rfl
      have h' := div_le_div_of_nonneg_right hW h.le
      unfold B
      rw [max_eq_left h.le]
      refine h'.trans_eq ?_
      have hs : 0<√t := sqrt_pos.mpr h
      field_simp [h.ne',hx'.ne']
      rw [sq_sqrt h.le] <;> ring
    · rw [heatKernel,if_neg h,zero_div]
      exact div_nonneg (mul_nonneg (heatTailConstant_pos _).le (sqrt_nonneg _)) (by positivity)

def heatTimeDerivative {n : ℕ} (x : Spatial n) (t : ℝ) : ℝ :=
  if 0<t then heatKernel x t*(-(n:ℝ)/(2*t)+‖x‖^2/(4*t^2)) else 0

theorem heatTime_hasDerivAt_off_origin {n : ℕ} (x : Spatial n) (t : ℝ)
    (h : x≠0 ∨ t≠0) : HasDerivAt (fun u=>heatKernel x u) (heatTimeDerivative x t) t := by
  by_cases hp:0<t
  · simpa [heatTimeDerivative,hp] using heatKernel_time_hasDerivAt x hp
  by_cases hn:t<0
  · have he : (fun u=>heatKernel x u)=ᶠ[𝓝 t] (fun _=>0) := by
      filter_upwards [Iio_mem_nhds hn] with v hv
      simp [heatKernel,not_lt.mpr (le_of_lt (show v<0 from hv))]
    simpa [heatTimeDerivative,hp] using (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he
  · have he : t=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
    subst t
    have hx : x≠0 := h.resolve_right (by simp)
    simpa [heatTimeDerivative] using heatTime_deriv_zero_lag hx

theorem heatTimeDerivative_decay_positive {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t) :
    |heatTimeDerivative x t|≤
      (((n:ℝ)/2)*heatDerivativeConstant n 2 0+(1/4:ℝ)*heatDerivativeConstant n 2 2)/
        (max ‖x‖ (√t))^(n+2) := by
  let R := max ‖x‖ (√t)
  have hR : 0<R := (sqrt_pos.mpr ht).trans_le (le_max_right _ _)
  have hs : 0<√t := sqrt_pos.mpr ht
  have h0 := normalizedHeat_derivative_decay x ht 2 0
  have h2 := normalizedHeat_derivative_decay x ht 2 2
  simp only [pow_zero,mul_one] at h0
  rw [heatTimeDerivative,if_pos ht,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)]
  calc
    _≤heatKernel x t*((n:ℝ)/(2*t)+‖x‖^2/(4*t^2)) := by
      apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by positivity)),
        abs_of_nonneg (by positivity)]
      ring
    _=((n:ℝ)/2)*(heatKernel x t/(√t)^2)+
        (1/4:ℝ)*(heatKernel x t*(‖x‖/√t)^2/(√t)^2) := by rw [sq_sqrt ht.le,div_pow,sq_sqrt ht.le];ring
    _≤((n:ℝ)/2)*(heatDerivativeConstant n 2 0/R^(n+2))+
        (1/4:ℝ)*(heatDerivativeConstant n 2 2/R^(n+2)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _=_ := by unfold R;ring

/-- Actual second derivative on every spatial line has inverse
parabolic decay with degree n+2. The direction is arbitrary, with
literal squared Euclidean norm factor. -/
theorem heatKernel_lineSecond_decay {n : ℕ} (x e : Spatial n) {t : ℝ} (ht : 0<t) :
    |heatKernel x t*(⟪x,e⟫_ℝ^2/(4*t^2)-‖e‖^2/(2*t))|≤‖e‖^2*
      ((1/2:ℝ)*heatDerivativeConstant n 2 0+(1/4:ℝ)*heatDerivativeConstant n 2 2)/
        (max ‖x‖ (√t))^(n+2) := by
  let R := max ‖x‖ (√t)
  have hR : 0<R := (sqrt_pos.mpr ht).trans_le (le_max_right _ _)
  have hs : 0<√t := sqrt_pos.mpr ht
  have hW := heatKernel_nonneg x t
  have h0 := normalizedHeat_derivative_decay x ht 2 0
  have h2 := normalizedHeat_derivative_decay x ht 2 2
  simp only [pow_zero,mul_one] at h0
  have hi := pow_le_pow_left₀ (abs_nonneg ⟪x,e⟫_ℝ) (abs_real_inner_le_norm x e) 2
  rw [sq_abs,mul_pow] at hi
  rw [abs_mul,abs_of_nonneg hW]
  calc
    _≤heatKernel x t*(⟪x,e⟫_ℝ^2/(4*t^2)+‖e‖^2/(2*t)) := by
      apply mul_le_mul_of_nonneg_left _ hW
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    _≤heatKernel x t*(‖x‖^2*‖e‖^2/(4*t^2)+‖e‖^2/(2*t)) := by
      apply mul_le_mul_of_nonneg_left _ hW
      exact add_le_add (div_le_div_of_nonneg_right hi (by positivity : 0≤4*t^2)) le_rfl
    _=‖e‖^2*((1/2:ℝ)*(heatKernel x t/(√t)^2)+
      (1/4:ℝ)*(heatKernel x t*(‖x‖/√t)^2/(√t)^2)) := by
      rw [sq_sqrt ht.le,div_pow,sq_sqrt ht.le]
      ring
    _≤‖e‖^2*((1/2:ℝ)*(heatDerivativeConstant n 2 0/R^(n+2))+
      (1/4:ℝ)*(heatDerivativeConstant n 2 2/R^(n+2))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))) (by positivity)
    _=_ := by unfold R;ring

end Caloric.Actual
