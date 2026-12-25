import R248.ActualSphereMeasure
namespace R248.Actual
open scoped RealInnerProductSpace
noncomputable section

lemma gamma_mid_sq {s t:ℝ} (hs:0<s) (ht:0<t):
    Real.Gamma ((s+t)/2)^2 ≤ Real.Gamma s*Real.Gamma t := by
  have h:=Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (show 0<(1/2:ℝ) by norm_num) (show 0<(1/2:ℝ) by norm_num) (by norm_num)
  rw [show 1/2*s+1/2*t=(s+t)/2 by ring,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at h
  have hm :0<(s+t)/2:=by positivity
  have hG:=Real.Gamma_pos_of_pos hm
  have hsq:=(sq_le_sq₀ hG.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr h
  simpa [mul_pow,Real.sq_sqrt (Real.Gamma_pos_of_pos hs).le,
    Real.sq_sqrt (Real.Gamma_pos_of_pos ht).le] using hsq

lemma gamma_half_ratio_bounds {x:ℝ} (hx:0<x):
    Real.Gamma (x+1/2)^2≤x*Real.Gamma x^2 ∧
      x^2*Real.Gamma x^2≤(x+1/2)*Real.Gamma (x+1/2)^2 := by
  have h1:=gamma_mid_sq hx (show 0<x+1 by positivity)
  have h2:=gamma_mid_sq (show 0<x+1/2 by positivity) (show 0<x+3/2 by positivity)
  rw [show (x+(x+1))/2=x+1/2 by ring,Real.Gamma_add_one hx.ne'] at h1
  rw [show (x+1/2+(x+3/2))/2=x+1 by ring,show x+3/2=x+1/2+1 by ring,
    Real.Gamma_add_one (show x+1/2≠0 by positivity),Real.Gamma_add_one hx.ne'] at h2
  constructor
  · nlinarith
  · simpa [mul_pow,mul_comm,mul_left_comm,mul_assoc,pow_two] using h2

theorem sphereRieszConstant_scaled_bounds {d:ℕ} (hd:2≤d):
    1/2≤sphereRieszConstant d*Real.sqrt (d:ℝ) ∧
      sphereRieszConstant d*Real.sqrt (d:ℝ)≤3 := by
  let D:ℝ:=d
  have hD:2≤D:=by dsimp [D]; exact_mod_cast hd
  have hD0:0<D:=by linarith
  let x:= (D-1)/2
  let a:=Real.Gamma x
  let b:=Real.Gamma (x+1/2)
  have hx:0<x:=by unfold x;linarith
  have ha:0<a:=Real.Gamma_pos_of_pos hx
  have hb:0<b:=Real.Gamma_pos_of_pos (by positivity)
  have hX:=gamma_half_ratio_bounds hx
  change b^2≤x*a^2 ∧ x^2*a^2≤(x+1/2)*b^2 at hX
  have hxa:D/4≤x:=by unfold x;linarith
  have hxD:x≤D:=by unfold x;linarith
  have hxl:x+1/2=D/2:=by unfold x;ring
  have hCL : sphereRieszConstant d = a/(Real.sqrt Real.pi*b) := by
    rw [sphereRieszConstant_gamma hd]
    change Real.Gamma x/(Real.sqrt Real.pi*Real.Gamma (D/2)) = _
    rw [←hxl]
  rw [hCL]
  change 1/2≤a/(Real.sqrt Real.pi*b)*Real.sqrt D ∧
    a/(Real.sqrt Real.pi*b)*Real.sqrt D≤3
  let Y:=a/(Real.sqrt Real.pi*b)*Real.sqrt D
  have hY:0<Y:=by unfold Y; positivity
  have hY2:Y^2=D*a^2/(Real.pi*b^2):=by
    unfold Y
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt hD0.le]
    ring
  have hπ:0<Real.pi:=Real.pi_pos
  have hπlt:Real.pi<4:=Real.pi_lt_four
  have hπgt:3<Real.pi:=Real.pi_gt_three
  have hlo: (1/4:ℝ)≤Y^2 := by
    rw [hY2,le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hX.1 hπ.le
    have h2 : Real.pi*x≤4*D := by nlinarith [mul_le_mul_of_nonneg_right hπlt.le hx.le]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg a)
    nlinarith
  have hhi : Y^2≤9 := by
    rw [hY2,div_le_iff₀ (by positivity)]
    have h1 : (D/4)^2≤x^2 := (sq_le_sq₀ (by positivity) hx.le).mpr hxa
    have h2:= (mul_le_mul_of_nonneg_right h1 (sq_nonneg a)).trans hX.2
    rw [hxl] at h2
    have h3:D*(D*a^2)≤D*(8*b^2) := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 hD0
    nlinarith [mul_le_mul_of_nonneg_right hπgt.le (sq_nonneg b)]
  change 1/2≤Y ∧ Y≤3
  constructor <;> nlinarith
#print axioms sphereRieszConstant_scaled_bounds
end
end R248.Actual
