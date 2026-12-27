import Caloric.ActualHeatDerivativeDecay
import Caloric.ActualUnitTaylor

/-! Genuine parabolic near/far kernel Taylor remainder. All line
variations take place in the true physical space-time metric; zero
lag away from the origin is handled by the proved derivative, not a
special regularity assumption. Draft. -/
noncomputable section
open scoped InnerProductSpace Topology NNReal
namespace Caloric.Actual
open Set Real Metric

def parabolicRadius {n : ℕ} (x : Spatial n) (t : ℝ) := max ‖x‖ (√|t|)

theorem parabolicRadius_distance {n : ℕ} (x : Spatial n) (t : ℝ) :
    dist (paraMake (x,t)) (paraMake ((0:Spatial n),(0:ℝ)))=parabolicRadius x t := by
  rw [parabolic_dist]
  simp [paraMake,parabolicRadius]

theorem parabolicRadius_perturb {n : ℕ} (x h : Spatial n) (t b : ℝ) {r : ℝ}
    (hr : 0≤r) (hh : ‖h‖≤r) (hb : |b|≤r^2) :
    parabolicRadius x t-r≤parabolicRadius (x+h) (t+b) := by
  have hd : dist (paraMake (x,t)) (paraMake (x+h,t+b))≤r := by
    rw [parabolic_dist]
    simp only [paraMake,timeValue_make]
    rw [show x-(x+h)=-h by abel,norm_neg,show t-(t+b)=-b by ring,abs_neg]
    exact max_le hh ((sqrt_le_sqrt hb).trans_eq (sqrt_sq hr))
  have h := dist_triangle (paraMake (x,t)) (paraMake (x+h,t+b)) (paraMake ((0:Spatial n),0))
  rw [parabolicRadius_distance,parabolicRadius_distance] at h
  linarith

def spatialSecondConstant (n : ℕ) := (1/2:ℝ)*heatDerivativeConstant n 2 0+(1/4:ℝ)*heatDerivativeConstant n 2 2

def timeFirstConstant (n : ℕ) := ((n:ℝ)/2)*heatDerivativeConstant n 2 0+(1/4:ℝ)*heatDerivativeConstant n 2 2

theorem spatialSecondConstant_pos (n : ℕ) : 0<spatialSecondConstant n := by
  unfold spatialSecondConstant
  have h := heatDerivativeConstant_pos n 2 0
  have h' := heatDerivativeConstant_pos n 2 2
  positivity

theorem timeFirstConstant_pos (n : ℕ) : 0<timeFirstConstant n := by
  unfold timeFirstConstant
  have h := heatDerivativeConstant_pos n 2 0
  have h' := heatDerivativeConstant_pos n 2 2
  positivity

theorem heatKernel_line_hasDerivAt {n : ℕ} (x e : Spatial n) {t : ℝ} (ht : 0<t) (u : ℝ) :
    HasDerivAt (fun v=>heatKernel (x+v • e) t)
      (-heatKernel (x+u • e) t/(2*t)*⟪x+u • e,e⟫_ℝ) u := by
  have h := (physicalHeat_spatial_hasFDerivAt (x+u • e) ht).comp u
    (((hasDerivAt_id u).smul_const e).const_add x).hasFDerivAt
  simpa [Function.comp_def,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mul_add] using h.hasDerivAt

theorem heatKernel_lineFirst_hasDerivAt {n : ℕ} (x e : Spatial n) {t : ℝ} (ht : 0<t) (u : ℝ) :
    HasDerivAt (fun v=>-heatKernel (x+v • e) t/(2*t)*⟪x+v • e,e⟫_ℝ)
      (heatKernel (x+u • e) t*(⟪x+u • e,e⟫_ℝ^2/(4*t^2)-‖e‖^2/(2*t))) u := by
  let f (v : ℝ) := heatKernel (x+v • e) t
  have hf := heatKernel_line_hasDerivAt x e ht u
  have hg := ((hasDerivAt_id u).mul_const (‖e‖^2)).const_add ⟪x,e⟫_ℝ
  have hh := (hf.neg.div_const (2*t)).mul hg
  convert hh using 1
  · funext v
    simp [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,Pi.mul_apply]
  · simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,id_eq,Pi.neg_apply]
    field_simp [ht.ne']
    ring

/-- Actual second-order spatial remainder with constant independent
of x,t, using a true segment separated from the pole. -/
theorem heatKernel_spatial_remainder {n : ℕ} (x h : Spatial n) (t : ℝ) {R : ℝ} (hR : 0<R)
    (hSep : ∀ u∈Icc (0:ℝ) 1,R≤parabolicRadius (x+u • h) t) :
    |heatKernel (x+h) t-heatKernel x t-⟪heatSpatialGradient x t,h⟫_ℝ|≤
      ‖h‖^2*spatialSecondConstant n/R^(n+2) := by
  by_cases ht:0<t
  · let f (u : ℝ) := heatKernel (x+u • h) t
    let g (u : ℝ) := -heatKernel (x+u • h) t/(2*t)*⟪x+u • h,h⟫_ℝ
    let q (u : ℝ) := heatKernel (x+u • h) t*(⟪x+u • h,h⟫_ℝ^2/(4*t^2)-‖h‖^2/(2*t))
    let M := ‖h‖^2*spatialSecondConstant n/R^(n+2)
    have hM : 0≤M := by unfold M;exact div_nonneg (mul_nonneg (sq_nonneg _) (spatialSecondConstant_pos _).le) (by positivity)
    have hf (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : HasDerivAt f (g u) u := heatKernel_line_hasDerivAt x h ht u
    have hg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : HasDerivAt g (q u) u := heatKernel_lineFirst_hasDerivAt x h ht u
    have hq (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : |q u|≤M := by
      have hh := heatKernel_lineSecond_decay (x+u • h) h ht
      change |q u|≤_ at hh
      have hsep := hSep u hu
      rw [parabolicRadius,abs_of_pos ht] at hsep
      exact hh.trans (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (spatialSecondConstant_pos _).le)
        (pow_pos hR _) (pow_le_pow_left₀ hR.le hsep _))
    have hB := actual_unit_second_order_remainder hM hf hg hq
    simpa [f,g,heatSpatialGradient,ht,real_inner_smul_left,M] using hB
  · simp [heatKernel,ht,heatSpatialGradient]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (spatialSecondConstant_pos _).le) (by positivity)

/-- Actual first time difference, allowing crossing through zero lag
only at nonzero spatial points. -/
theorem heatKernel_time_difference {n : ℕ} (x : Spatial n) (t b : ℝ) {R : ℝ} (hR : 0<R)
    (hSep : ∀ u∈Icc (0:ℝ) 1,R≤parabolicRadius x (t+u*b)) :
    |heatKernel x (t+b)-heatKernel x t|≤|b| * timeFirstConstant n/R^(n+2) := by
  let f (u : ℝ) := heatKernel x (t+u*b)
  let g (u : ℝ) := heatTimeDerivative x (t+u*b)*b
  let M := |b| * timeFirstConstant n/R^(n+2)
  have hf (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : HasDerivAt f (g u) u := by
    have h0 : x≠0∨t+u*b≠0 := by
      by_contra! h
      have hh := hSep u hu
      simp [parabolicRadius,h.1,h.2] at hh
      exact hR.not_ge hh
    simpa [f,g,Function.comp_def] using (heatTime_hasDerivAt_off_origin x _ h0).comp u
      (((hasDerivAt_id u).mul_const b).const_add t)
  have hg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : |g u|≤M := by
    by_cases ht:0<t+u*b
    · have hh := heatTimeDerivative_decay_positive x ht
      have hsep := hSep u hu
      rw [parabolicRadius,abs_of_pos ht] at hsep
      unfold g M
      rw [abs_mul]
      have hh' : |heatTimeDerivative x (t+u*b)|≤timeFirstConstant n/R^(n+2) :=
        hh.trans (div_le_div_of_nonneg_left (timeFirstConstant_pos _).le (pow_pos hR _) (pow_le_pow_left₀ hR.le hsep _))
      calc
        _≤(timeFirstConstant n/R^(n+2))*|b| := mul_le_mul_of_nonneg_right hh' (abs_nonneg _)
        _=_ := by ring
    · simp [g,heatTimeDerivative,ht]
      exact div_nonneg (mul_nonneg (abs_nonneg _) (timeFirstConstant_pos _).le) (by positivity)
  simpa [f,M] using actual_unit_first_difference hf hg

/-- Complete true physical parabolic Taylor estimate at a point
away from the pole. Far distance ≥2r is sufficient. The sign of the
time increment is unrestricted. -/
theorem heatKernel_parabolic_remainder {n : ℕ} (x h : Spatial n) (t b : ℝ)
    {r : ℝ} (hr : 0<r) (hh : ‖h‖≤r) (hb : |b|≤r^2)
    (hfar : 2*r≤parabolicRadius x t) :
    |heatKernel (x+h) (t+b)-heatKernel x t-⟪heatSpatialGradient x t,h⟫_ℝ|≤
      r^2*((2:ℝ)^(n+2)*(spatialSecondConstant n+timeFirstConstant n))/
        (parabolicRadius x t)^(n+2) := by
  let R := parabolicRadius x t / 2
  have hR : 0<R := by unfold R;linarith
  have hS (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : R≤parabolicRadius (x+u • h) t := by
    have hn : ‖u • h‖≤r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤u from hu.1)]
      exact (mul_le_of_le_one_left (norm_nonneg h) hu.2).trans hh
    have h := parabolicRadius_perturb x (u • h) t 0 hr.le hn (by simp;positivity)
    rw [add_zero] at h
    unfold R
    linarith
  have hT (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : R≤parabolicRadius (x+h) (t+u*b) := by
    have hn : |u*b|≤r^2 := by rw [abs_mul,abs_of_nonneg (show 0≤u from hu.1)]; exact (mul_le_of_le_one_left (abs_nonneg b) hu.2).trans hb
    have h := parabolicRadius_perturb x h t (u*b) hr.le hh hn
    unfold R
    linarith
  have h₁ := heatKernel_spatial_remainder x h t hR hS
  have h₂ := heatKernel_time_difference (x+h) t b hR hT
  have hnorm : ‖h‖^2≤r^2 := pow_le_pow_left₀ (norm_nonneg _) hh _
  calc
    _≤|heatKernel (x+h) (t+b)-heatKernel (x+h) t|+
      |heatKernel (x+h) t-heatKernel x t-⟪heatSpatialGradient x t,h⟫_ℝ| := by
      have he : heatKernel (x+h) (t+b)-heatKernel x t-⟪heatSpatialGradient x t,h⟫_ℝ =
        (heatKernel (x+h) (t+b)-heatKernel (x+h) t)+(heatKernel (x+h) t-heatKernel x t-⟪heatSpatialGradient x t,h⟫_ℝ) := by ring
      rw [he]
      exact abs_add_le _ _
    _≤|b| * timeFirstConstant n/R^(n+2)+‖h‖^2*spatialSecondConstant n/R^(n+2) := add_le_add h₂ h₁
    _≤r^2*timeFirstConstant n/R^(n+2)+r^2*spatialSecondConstant n/R^(n+2) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (timeFirstConstant_pos _).le) (by positivity)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (spatialSecondConstant_pos _).le) (by positivity)
    _=_ := by unfold R;rw [div_pow];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

end Caloric.Actual
