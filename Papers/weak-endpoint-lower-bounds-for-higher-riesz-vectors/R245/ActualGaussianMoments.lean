import R245.ActualHeatGaussian
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma gaussian_second (μ:ℝ) (v:ℝ≥0) :
    ∫ y:ℝ,y^2 ∂gaussianReal μ v=μ^2+(v:ℝ) := by
  have h := variance_def' (memLp_id_gaussianReal (μ:=μ) (v:=v) 2)
  rw [variance_id_gaussianReal] at h
  change (v:ℝ)=(∫ y:ℝ,y^2 ∂gaussianReal μ v)-(∫ y:ℝ,y ∂gaussianReal μ v)^2 at h
  rw [integral_id_gaussianReal] at h
  linarith

lemma gaussian_fourth_centered (v:ℝ≥0) :
    ∫ y:ℝ,y^4 ∂gaussianReal 0 v=3*(v:ℝ)^2 := by
  have h := iteratedDeriv_mgf_zero (X:=fun y:ℝ=>y) (μ:=gaussianReal 0 v) (by simp) 4
  rw [mgf_fun_id_gaussianReal] at h
  have h0 : (fun t:ℝ=>Real.exp (0*t+(v:ℝ)*t^2/2))=fun t=>Real.exp ((v:ℝ)*t^2/2) := by
    funext t; simp
  rw [h0] at h
  let F := fun t:ℝ=>Real.exp ((v:ℝ)*t^2/2)
  have hF (t:ℝ) : HasDerivAt F ((v:ℝ)*t*F t) t := by
    unfold F
    convert (Real.hasDerivAt_exp ((v:ℝ)*t^2/2)).comp t
      ((((hasDerivAt_id t).pow 2).const_mul (v:ℝ)).div_const 2) using 1
    simp only [id_eq]
    ring
  have h1 : deriv F=fun t=>(v:ℝ)*t*F t := funext fun t=>(hF t).deriv
  have h2 : deriv (deriv F)=fun t=>((v:ℝ)+(v:ℝ)^2*t^2)*F t := by
    rw [h1]
    funext t
    convert (((hasDerivAt_id t).const_mul (v:ℝ)).mul (hF t)).deriv using 1
    simp only [id_eq]
    ring
  have h3 : deriv (deriv (deriv F))=fun t=>(3*(v:ℝ)^2*t+(v:ℝ)^3*t^3)*F t := by
    rw [h2]
    funext t
    convert (((((hasDerivAt_id t).pow 2).const_mul ((v:ℝ)^2)).const_add (v:ℝ)).mul (hF t)).deriv using 1
    simp only [id_eq]
    ring
  have h4 : deriv (deriv (deriv (deriv F)))=fun t=>(3*(v:ℝ)^2+6*(v:ℝ)^3*t^2+(v:ℝ)^4*t^4)*F t := by
    rw [h3]
    funext t
    convert (((((hasDerivAt_id t).const_mul (3*(v:ℝ)^2)).add
      (((hasDerivAt_id t).pow 3).const_mul ((v:ℝ)^3)))).mul (hF t)).deriv using 1
    simp only [id_eq]
    ring
  change iteratedDeriv 4 F 0=(∫ y:ℝ,y^4 ∂gaussianReal 0 v) at h
  rw [iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_one,h4] at h
  simpa [F] using h.symm

lemma heat1_gauss_moment_one (t b x:ℝ) (ht:0<t) (hb:0≤b) :
    ∫ y,y*(heat1 t x y*Real.exp (-b*y^2))=
      ((Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t)))*(x/(1+4*b*t)) := by
  let v := 1+4*b*t
  have hv:0<v := by dsimp [v]; positivity
  let r : ℝ≥0 := ⟨2*t/v,by positivity⟩
  have hr:r≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [r] at hh; exact ne_of_gt (by positivity : 0<2*t/v) hh
  let c := (Real.sqrt v)⁻¹*Real.exp (-b*x^2/v)
  have he (y:ℝ) : y*(heat1 t x y*Real.exp (-b*y^2))=
      c*(gaussianPDFReal (x/v) r y*y) := by
    rw [heat1_gauss_product t b x y ht hb]
    dsimp [c,v,r]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := integral_gaussianReal_eq_integral_smul (μ:=x/v) (v:=r) (f:=fun y:ℝ=>y) hr
  rw [integral_id_gaussianReal] at hh
  simp only [smul_eq_mul] at hh
  rw [← hh]

lemma heat1_gauss_moment_two (t b x:ℝ) (ht:0<t) (hb:0≤b) :
    ∫ y,y^2*(heat1 t x y*Real.exp (-b*y^2))=
      ((Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t)))*
      ((x/(1+4*b*t))^2+2*t/(1+4*b*t)) := by
  let v := 1+4*b*t
  have hv:0<v := by dsimp [v]; positivity
  let r : ℝ≥0 := ⟨2*t/v,by positivity⟩
  have hr:r≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [r] at hh; exact ne_of_gt (by positivity : 0<2*t/v) hh
  let c := (Real.sqrt v)⁻¹*Real.exp (-b*x^2/v)
  have he (y:ℝ) : y^2*(heat1 t x y*Real.exp (-b*y^2))=
      c*(gaussianPDFReal (x/v) r y*y^2) := by
    rw [heat1_gauss_product t b x y ht hb]
    dsimp [c,v,r]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := integral_gaussianReal_eq_integral_smul (μ:=x/v) (v:=r) (f:=fun y:ℝ=>y^2) hr
  rw [gaussian_second] at hh
  simp only [smul_eq_mul] at hh
  rw [← hh]
  rfl

lemma heat1_gauss_poly_integrable (t b x:ℝ) (ht:0<t) (hb:0≤b) (k:ℕ) :
    Integrable (fun y=>y^k*(heat1 t x y*Real.exp (-b*y^2))) := by
  let v := 1+4*b*t
  have hv:0<v := by dsimp [v]; positivity
  let r : ℝ≥0 := ⟨2*t/v,by positivity⟩
  have hr:r≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [r] at hh; exact ne_of_gt (by positivity : 0<2*t/v) hh
  let c := (Real.sqrt v)⁻¹*Real.exp (-b*x^2/v)
  have he (y:ℝ) : y^k*(heat1 t x y*Real.exp (-b*y^2))=
      c*(gaussianPDFReal (x/v) r y*y^k) := by
    rw [heat1_gauss_product t b x y ht hb]
    dsimp [c,v,r]
    ring
  simp_rw [he]
  apply Integrable.const_mul
  have hi : Integrable (fun y:ℝ=>y^k) (gaussianReal (x/v) r) :=
    integrable_pow_of_mem_interior_integrableExpSet (X:=fun y:ℝ=>y) (μ:=gaussianReal (x/v) r) (by simp) k
  rw [gaussianReal_of_var_ne_zero _ hr] at hi
  have hj := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF (x/v) r)
    (Eventually.of_forall fun _=>gaussianPDF_lt_top)).1 hi
  simpa [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using hj

lemma heat1_gauss_grad_integral (t b x:ℝ) (ht:0<t) (hb:0≤b) :
    ∫ y,((y-x)/(2*t))*(heat1 t x y*Real.exp (-b*y^2))=
      (-2*b*x/(1+4*b*t))*((Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t))) := by
  have he (y:ℝ) : ((y-x)/(2*t))*(heat1 t x y*Real.exp (-b*y^2))=
      (1/(2*t))*(y*(heat1 t x y*Real.exp (-b*y^2))-x*(heat1 t x y*Real.exp (-b*y^2))) := by ring
  simp_rw [he]
  rw [integral_const_mul,integral_sub (heat1_gauss_poly_integrable t b x ht hb 1 |>.congr (Eventually.of_forall fun _=>by simp))
    ((heat1_gauss_poly_integrable t b x ht hb 0 |>.congr (Eventually.of_forall fun _=>by simp)).const_mul x),
    integral_const_mul,heat1_gauss_moment_one t b x ht hb,heat1_gauss_integral t b x ht hb]
  field_simp [ne_of_gt ht,ne_of_gt (by positivity : 0<1+4*b*t)]
  <;> ring

end
end R245
