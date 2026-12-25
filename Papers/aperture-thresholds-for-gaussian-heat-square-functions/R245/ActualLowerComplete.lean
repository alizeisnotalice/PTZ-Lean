import R245.ActualHeatGaussian

-- FILE ActualGaussianMoments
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

-- FILE ActualGaussianProduct
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def gaussMass1 (t b x:ℝ) : ℝ :=
  (Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t))

def gaussMass {d:ℕ} (t b:ℝ) (x:HeatSpace d) : ℝ :=
  ∏ i,gaussMass1 t b (x i)

lemma gaussMass1_pos (t b x:ℝ) (ht:0<t) (hb:0≤b) : 0<gaussMass1 t b x := by
  unfold gaussMass1
  positivity

lemma gaussMass_pos {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0<t) (hb:0≤b) :
    0<gaussMass t b x :=
  Finset.prod_pos fun _ _=>gaussMass1_pos t b _ ht hb

lemma gaussMass_exp {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0<t) (hb:0≤b) :
    gaussMass t b x=(1+4*b*t)^(-(d:ℝ)/2)*Real.exp (-b*radiusSq x/(1+4*b*t)) := by
  unfold gaussMass gaussMass1 radiusSq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow,← Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1; ring
  · congr 1
    rw [← Finset.sum_div,← Finset.mul_sum]

lemma heat_gauss_factor {d:ℕ} (t b:ℝ) (x y:HeatSpace d) :
    heatKernel d t x y*Real.exp (-b*radiusSq y)=
      ∏ i,heat1 t (x i) (y i)*Real.exp (-b*(y i)^2) := by
  unfold heatKernel radiusSq
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]

theorem heat_gauss_integral {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0<t) (hb:0≤b) :
    ∫ y:HeatSpace d,heatKernel d t x y*Real.exp (-b*radiusSq y)=gaussMass t b x := by
  simp_rw [heat_gauss_factor t b x]
  rw [integral_fintype_prod_volume_eq_prod (Fin d) (fun i y=>heat1 t (x i) y*Real.exp (-b*y^2))]
  simp_rw [heat1_gauss_integral t b _ ht hb]
  rfl

lemma heat_gauss_integrable {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0<t) (hb:0≤b) :
    Integrable (fun y:HeatSpace d=>heatKernel d t x y*Real.exp (-b*radiusSq y)) := by
  simp_rw [heat_gauss_factor t b x]
  have h (i:Fin d) : Integrable (fun y=>heat1 t (x i) y*Real.exp (-b*y^2)) :=
    (heat1_gauss_poly_integrable t b (x i) ht hb 0).congr (Eventually.of_forall fun _=>by simp)
  simpa [volume_pi] using Integrable.fin_nat_prod h

lemma product_single_factor {d:ℕ} (i:Fin d) (a:Fin d→ℝ) (c:ℝ) :
    c*(∏ j,a j)=∏ j,if j=i then c*a j else a j := by
  classical
  have he (j:Fin d) : (if j=i then c*a j else a j)=(if j=i then c else 1)*a j := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp

lemma heat_gauss_moment_factor {d:ℕ} (t b:ℝ) (x y:HeatSpace d) (i:Fin d) :
    (y i)^2*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      ∏ j,if j=i then (y j)^2*(heat1 t (x j) (y j)*Real.exp (-b*(y j)^2))
        else heat1 t (x j) (y j)*Real.exp (-b*(y j)^2) := by
  rw [heat_gauss_factor,product_single_factor i]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij:j=i
  · subst j; simp
  · simp [hij]

lemma heat_gauss_moment_coord_integrable {d:ℕ} (t b:ℝ) (x:HeatSpace d) (i:Fin d)
    (ht:0<t) (hb:0≤b) :
    Integrable (fun y:HeatSpace d=>(y i)^2*(heatKernel d t x y*Real.exp (-b*radiusSq y))) := by
  simp_rw [heat_gauss_moment_factor t b x _ i]
  have h (j:Fin d) : Integrable (fun y=>if j=i then y^2*(heat1 t (x j) y*Real.exp (-b*y^2)) else
      heat1 t (x j) y*Real.exp (-b*y^2)) := by
    by_cases hij:j=i
    · simpa [hij] using heat1_gauss_poly_integrable t b (x j) ht hb 2
    · simpa [hij] using (heat1_gauss_poly_integrable t b (x j) ht hb 0)
  simpa [volume_pi] using Integrable.fin_nat_prod h

lemma heat_gauss_moment_coord {d:ℕ} (t b:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0<t) (hb:0≤b) :
    ∫ y:HeatSpace d,(y i)^2*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      (((x i)/(1+4*b*t))^2+2*t/(1+4*b*t))*gaussMass t b x := by
  simp_rw [heat_gauss_moment_factor t b x _ i]
  rw [integral_fintype_prod_volume_eq_prod (Fin d) (fun j y=>if j=i then y^2*(heat1 t (x j) y*Real.exp (-b*y^2)) else heat1 t (x j) y*Real.exp (-b*y^2))]
  have he (j:Fin d) : (∫ y:ℝ,if j=i then y^2*(heat1 t (x j) y*Real.exp (-b*y^2)) else heat1 t (x j) y*Real.exp (-b*y^2)) =
      if j=i then (((x i)/(1+4*b*t))^2+2*t/(1+4*b*t))*gaussMass1 t b (x j) else gaussMass1 t b (x j) := by
    by_cases hij:j=i
    · subst j
      simp only [if_pos rfl,if_true]
      rw [heat1_gauss_moment_two t b _ ht hb]
      unfold gaussMass1; ring
    · simp only [if_neg hij]
      exact heat1_gauss_integral t b (x j) ht hb
  simp_rw [he]
  rw [← product_single_factor,gaussMass]

lemma heat_gauss_radius_integrable {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0<t) (hb:0≤b) :
    Integrable (fun y:HeatSpace d=>radiusSq y*(heatKernel d t x y*Real.exp (-b*radiusSq y))) := by
  simp_rw [radiusSq,Finset.sum_mul]
  exact integrable_finset_sum _ fun i _=>heat_gauss_moment_coord_integrable t b x i ht hb

theorem heat_gauss_radius_integral {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0<t) (hb:0≤b) :
    ∫ y:HeatSpace d,radiusSq y*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      (radiusSq x/(1+4*b*t)^2+(d:ℝ)*2*t/(1+4*b*t))*gaussMass t b x := by
  have hfun : (fun y:HeatSpace d=>radiusSq y*(heatKernel d t x y*Real.exp (-b*radiusSq y)))=
    fun y=>∑ i,(y i)^2*(heatKernel d t x y*Real.exp (-b*radiusSq y)) := by
      funext y; rw [show radiusSq y=∑ i,(y i)^2 from rfl,Finset.sum_mul]
  rw [hfun,integral_finset_sum _ (fun i _=>heat_gauss_moment_coord_integrable t b x i ht hb)]
  simp_rw [heat_gauss_moment_coord t b x _ ht hb]
  rw [← Finset.sum_mul]
  congr 1
  unfold radiusSq
  simp_rw [div_pow]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
  ring

theorem heatP_gauss {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0<t) :
    heatP t (gaussInput d) x=(gaussMass t (1/2) x:ℂ) := by
  unfold heatP
  rw [if_neg (ne_of_gt ht)]
  have he (y:HeatSpace d) : (heatKernel d t x y:ℂ)*gaussInput d y=
    ((heatKernel d t x y*Real.exp (-(1/2:ℝ)*radiusSq y):ℝ):ℂ) := by
      unfold gaussInput
      rw [Complex.ofReal_mul]
      congr 1
      congr 1
      ring
  simp_rw [he,integral_complex_ofReal,heat_gauss_integral t (1/2) x ht (by norm_num)]

lemma heat_gauss_grad_factor {d:ℕ} (t b:ℝ) (x y:HeatSpace d) (i:Fin d) :
    ((y i-x i)/(2*t))*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      ∏ j,if j=i then ((y j-x j)/(2*t))*(heat1 t (x j) (y j)*Real.exp (-b*(y j)^2))
        else heat1 t (x j) (y j)*Real.exp (-b*(y j)^2) := by
  rw [heat_gauss_factor,product_single_factor i]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij:j=i
  · subst j; simp
  · simp [hij]

theorem heat_gauss_grad_integral {d:ℕ} (t b:ℝ) (x:HeatSpace d) (i:Fin d)
    (ht:0<t) (hb:0≤b) :
    ∫ y:HeatSpace d,((y i-x i)/(2*t))*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      (-2*b*x i/(1+4*b*t))*gaussMass t b x := by
  simp_rw [heat_gauss_grad_factor t b x _ i]
  rw [integral_fintype_prod_volume_eq_prod (Fin d) (fun j y=>if j=i then ((y-x j)/(2*t))*(heat1 t (x j) y*Real.exp (-b*y^2)) else heat1 t (x j) y*Real.exp (-b*y^2))]
  have he (j:Fin d) : (∫ y:ℝ,if j=i then ((y-x j)/(2*t))*(heat1 t (x j) y*Real.exp (-b*y^2)) else heat1 t (x j) y*Real.exp (-b*y^2)) =
      if j=i then (-2*b*x i/(1+4*b*t))*gaussMass1 t b (x j) else gaussMass1 t b (x j) := by
    by_cases hij:j=i
    · subst j
      simp only [if_pos rfl,if_true]
      exact heat1_gauss_grad_integral t b (x i) ht hb
    · simp only [if_neg hij]
      exact heat1_gauss_integral t b (x j) ht hb
  simp_rw [he]
  rw [← product_single_factor,gaussMass]

theorem heatGrad_gauss {d:ℕ} (t:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0<t) :
    heatGrad t (gaussInput d) i x=((-x i/(1+2*t))*gaussMass t (1/2) x:ℝ) := by
  unfold heatGrad
  have he (y:HeatSpace d) : (((y i-x i)/(2*t))*heatKernel d t x y:ℝ)*gaussInput d y =
      ((((y i-x i)/(2*t))*(heatKernel d t x y*Real.exp (-(1/2:ℝ)*radiusSq y)):ℝ):ℂ) := by
    unfold gaussInput
    push_cast
    have he' : -(radiusSq y:ℂ)/2=-(1/2:ℂ)*(radiusSq y:ℂ) := by ring
    rw [he']
    ring
  simp_rw [he,integral_complex_ofReal,heat_gauss_grad_integral t (1/2) x i ht (by norm_num)]
  congr 1
  ring_nf

theorem heatGradSq_gauss {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0<t) :
    heatGradSq t (gaussInput d) x=(1+2*t)^(-(d:ℝ)-2)*radiusSq x*Real.exp (-radiusSq x/(1+2*t)) := by
  unfold heatGradSq
  simp_rw [heatGrad_gauss t x _ ht,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,div_pow,neg_sq]
  rw [← Finset.sum_mul,← Finset.sum_div]
  change radiusSq x/(1+2*t)^2*gaussMass t (1/2) x^2=_
  have hmass : gaussMass t (1/2) x^2=(1+2*t)^(-(d:ℝ))*Real.exp (-radiusSq x/(1+2*t)) := by
    rw [gaussMass_exp t (1/2) x ht (by norm_num)]
    have hu : 1+4*(1/2:ℝ)*t=1+2*t := by ring
    rw [hu,mul_pow,← Real.rpow_natCast ((1+2*t)^(-(d:ℝ)/2)) (2:ℕ),← Real.rpow_mul (by positivity),← Real.exp_nat_mul]
    push_cast
    congr 1 <;> ring
  rw [hmass]

  have hk : (1+2*t)^(-(d:ℝ)-2)=(1+2*t)^(-(d:ℝ))*((1+2*t)^2)⁻¹ := by
    rw [sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_neg (by positivity : 0≤1+2*t) (2:ℝ),Real.rpow_two]
  rw [hk]
  ring

end
end R245

-- FILE ActualGaussianQ
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Literal formula (7) for the real Euclidean heat kernel, actual Gaussian
input and actual second heat averaging, with every coefficient explicit. -/
theorem actualQ_gauss_exact {d:ℕ} (p lam t:ℝ) (x:HeatSpace d) (ht:0<t) (hlam:0<lam) :
    actualQ lam t (gaussInput d) x=
      ENNReal.ofReal (Real.exp (-radiusSq x) *
       (Real.exp (exponent d p lam t (radiusSq x)) *
        (radiusSq x/(1+cParam lam*t)^2+2*(d:ℝ)*lam*t/((1+2*t)*(1+cParam lam*t))))) := by
  let u:=1+2*t
  let v:=1+cParam lam*t
  let b:=u⁻¹
  let w:=1+4*b*(lam*t)
  have hu:0<u := by dsimp [u]; positivity
  have hv:0<v := by dsimp [v,cParam]; positivity
  have hb:0<b := by dsimp [b]; positivity
  have hlt:0<lam*t := mul_pos hlam ht
  have hw:0<w := by dsimp [w]; positivity
  have hwu:w=v/u := by dsimp [w,b,u,v,cParam]; field_simp; ring
  have hbdiv:b/w=v⁻¹ := by rw [hwu]; dsimp [b]; field_simp [ne_of_gt hu,ne_of_gt hv]
  unfold actualQ heatPos
  rw [if_neg (ne_of_gt hlt)]
  simp_rw [heatGradSq_gauss t _ ht]
  change (∫⁻ y:HeatSpace d,ENNReal.ofReal (heatKernel d (lam*t) x y)*
    ENNReal.ofReal (u^(-(d:ℝ)-2)*radiusSq y*Real.exp (-radiusSq y/u)))=_
  have he (y:HeatSpace d) : -radiusSq y/u=-b*radiusSq y := by dsimp [b]; ring
  have hterm (y:HeatSpace d) : ENNReal.ofReal (heatKernel d (lam*t) x y)*
    ENNReal.ofReal (u^(-(d:ℝ)-2)*radiusSq y*Real.exp (-radiusSq y/u))=
      ENNReal.ofReal (u^(-(d:ℝ)-2))*ENNReal.ofReal (radiusSq y*(heatKernel d (lam*t) x y*Real.exp (-b*radiusSq y))) := by
    rw [he,← ENNReal.ofReal_mul (heatKernel_nonneg _ _ _),← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [hterm]
  have hm : Measurable (fun y=>ENNReal.ofReal (radiusSq y*(heatKernel d (lam*t) x y*Real.exp (-b*radiusSq y)))) := by
    unfold heatKernel heat1 radiusSq
    fun_prop
  rw [lintegral_const_mul _ hm]
  have hi := heat_gauss_radius_integrable (lam*t) b x hlt hb.le
  have hp (y:HeatSpace d):0≤radiusSq y*(heatKernel d (lam*t) x y*Real.exp (-b*radiusSq y)) :=
    mul_nonneg (radiusSq_nonneg _) (mul_nonneg (heatKernel_nonneg _ _ _) (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),
    heat_gauss_radius_integral (lam*t) b x hlt hb.le,← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (u^(-(d:ℝ)-2)*((radiusSq x/w^2+(d:ℝ)*2*(lam*t)/w)*gaussMass (lam*t) b x))=_
  rw [gaussMass_exp (lam*t) b x hlt hb.le]
  change ENNReal.ofReal (u^(-(d:ℝ)-2)*((radiusSq x/w^2+(d:ℝ)*2*(lam*t)/w)*
    (w^(-(d:ℝ)/2)*Real.exp (-b*radiusSq x/w))))=_
  congr 1
  have hbr : radiusSq x/w^2+(d:ℝ)*2*(lam*t)/w =
      u^2*(radiusSq x/v^2+2*(d:ℝ)*lam*t/(u*v)) := by
    rw [hwu]
    field_simp [ne_of_gt hu,ne_of_gt hv]
    <;> ring
  have hpow : u^(-(d:ℝ)-2)*u^2*w^(-(d:ℝ)/2)=
      u^(-(d:ℝ)/2)*v^(-(d:ℝ)/2) := by
    rw [← Real.rpow_two u,← Real.rpow_add hu,show -(d:ℝ)-2+2=-(d:ℝ) by ring,
      hwu,Real.div_rpow hv.le hu.le,div_eq_mul_inv,← Real.rpow_neg hu.le]
    calc
      _ = (u^(-(d:ℝ))*u^(-(-(d:ℝ)/2)))*v^(-(d:ℝ)/2) := by ring
      _ = _ := by rw [← Real.rpow_add hu]; congr 2; ring
  have he2 : -b*radiusSq x/w= -radiusSq x/v := by
    calc _ = -(b/w)*radiusSq x := by ring
      _ = _ := by rw [hbdiv]; ring
  have hexp : Real.exp (-radiusSq x)*Real.exp (exponent d p lam t (radiusSq x)) =
      u^(-(d:ℝ)/2)*v^(-(d:ℝ)/2)*Real.exp (-radiusSq x/v) := by
    unfold exponent
    change Real.exp (-radiusSq x)*Real.exp (-(d/2:ℝ)*(Real.log u+Real.log v)+radiusSq x*(1-1/v))=_
    rw [Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hv,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = (u^(-(d:ℝ)-2)*u^2*w^(-(d:ℝ)/2)*Real.exp (-radiusSq x/v))*
        (radiusSq x/v^2+2*(d:ℝ)*lam*t/(u*v)) := by rw [hbr,he2]; ring
    _ = _ := by rw [hpow,← hexp]; dsimp [u,v]; ring


/-- Direct lower comparison against the precise integrand used by the
already checked endpoint and supercritical scalar Taylor estimates. -/
theorem actualQ_gauss_lower {d:ℕ} (p lam t:ℝ) (x:HeatSpace d) (ht:0<t) (hlam:0<lam) :
    ENNReal.ofReal (Real.exp (-radiusSq x)) *
      ENNReal.ofReal (Real.exp (exponent d p lam t (radiusSq x)) *
        (radiusSq x/(1+cParam lam*t)^2)) ≤ actualQ lam t (gaussInput d) x := by
  rw [actualQ_gauss_exact p lam t x ht hlam,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hs := radiusSq_nonneg x
  have hc := cParam_pos hlam.le
  gcongr
  exact le_add_of_nonneg_right (by positivity)

end
end R245

-- FILE ActualGaussianShell
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

def gaussWeight1 (p z:ℝ) : ℝ := Real.exp (-p*z^2/2)
def gaussWeightMass1 (p:ℝ) : ℝ := Real.sqrt (2*Real.pi/p)
def gaussWeight {d:ℕ} (p:ℝ) (x:HeatSpace d) : ℝ := Real.exp (-p*radiusSq x/2)
def gaussWeightMass (p:ℝ) (d:ℕ) : ℝ := gaussWeightMass1 p ^ d

lemma gaussWeightMass_pos {p:ℝ} (hp:0<p) (d:ℕ) : 0<gaussWeightMass p d := by
  unfold gaussWeightMass gaussWeightMass1
  positivity

lemma gaussWeight1_pdf {p:ℝ} (hp:0<p) (z:ℝ) :
    gaussWeight1 p z=gaussWeightMass1 p*gaussianPDFReal 0 ⟨p⁻¹,by positivity⟩ z := by
  rw [gaussWeight1,gaussWeightMass1,gaussianPDFReal_def]
  simp only [NNReal.coe_mk,sub_zero]
  have hs : Real.sqrt (2*Real.pi/p)=Real.sqrt (2*Real.pi*p⁻¹) := by rw [div_eq_mul_inv]
  rw [hs,← mul_assoc,mul_inv_cancel₀ (by positivity : Real.sqrt (2*Real.pi*p⁻¹)≠0),one_mul]
  congr 1
  field_simp [ne_of_gt hp]; ring

lemma gaussWeight1_integrable {p:ℝ} (hp:0<p) (k:ℕ) :
    Integrable (fun z:ℝ=>z^k*gaussWeight1 p z) := by
  let v : ℝ≥0 := ⟨p⁻¹,by positivity⟩
  have hv:v≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [v] at hh; exact inv_ne_zero (ne_of_gt hp) hh
  have he (z:ℝ): z^k*gaussWeight1 p z=gaussWeightMass1 p*(gaussianPDFReal 0 v z*z^k) := by
    rw [gaussWeight1_pdf hp z]; dsimp [v]; ring
  simp_rw [he]
  apply Integrable.const_mul
  have hi : Integrable (fun z:ℝ=>z^k) (gaussianReal 0 v) :=
    integrable_pow_of_mem_interior_integrableExpSet (X:=fun z:ℝ=>z) (μ:=gaussianReal 0 v) (by simp) k
  rw [gaussianReal_of_var_ne_zero _ hv] at hi
  have hj := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (Eventually.of_forall fun _=>gaussianPDF_lt_top)).1 hi
  simpa [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using hj

lemma gaussWeight1_mass {p:ℝ} (hp:0<p) : ∫ z,gaussWeight1 p z=gaussWeightMass1 p := by
  simp_rw [gaussWeight1_pdf hp]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ (by
    intro h; have hh:=congrArg NNReal.toReal h; change p⁻¹=0 at hh; exact inv_ne_zero (ne_of_gt hp) hh),mul_one]

lemma gaussWeight1_second {p:ℝ} (hp:0<p) :
    ∫ z,z^2*gaussWeight1 p z=gaussWeightMass1 p*p⁻¹ := by
  let v : ℝ≥0 := ⟨p⁻¹,by positivity⟩
  have hv:v≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [v] at hh; exact inv_ne_zero (ne_of_gt hp) hh
  have he (z:ℝ): z^2*gaussWeight1 p z=gaussWeightMass1 p*(gaussianPDFReal 0 v z*z^2) := by
    rw [gaussWeight1_pdf hp z]; dsimp [v]; ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := integral_gaussianReal_eq_integral_smul (μ:=0) (v:=v) (f:=fun z:ℝ=>z^2) hv
  rw [gaussian_second] at hh
  simp only [smul_eq_mul,zero_pow (by norm_num:2≠0),zero_add] at hh
  rw [← hh]
  rfl

lemma gaussWeight1_fourth {p:ℝ} (hp:0<p) :
    ∫ z,z^4*gaussWeight1 p z=gaussWeightMass1 p*(3*(p⁻¹)^2) := by
  let v : ℝ≥0 := ⟨p⁻¹,by positivity⟩
  have hv:v≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [v] at hh; exact inv_ne_zero (ne_of_gt hp) hh
  have he (z:ℝ): z^4*gaussWeight1 p z=gaussWeightMass1 p*(gaussianPDFReal 0 v z*z^4) := by
    rw [gaussWeight1_pdf hp z]; dsimp [v]; ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := integral_gaussianReal_eq_integral_smul (μ:=0) (v:=v) (f:=fun z:ℝ=>z^4) hv
  rw [gaussian_fourth_centered] at hh
  simp only [smul_eq_mul] at hh
  rw [← hh]
  rfl

lemma gaussWeight_factor {d:ℕ} (p:ℝ) (x:HeatSpace d) :
    gaussWeight p x=∏ i,gaussWeight1 p (x i) := by
  unfold gaussWeight gaussWeight1 radiusSq
  rw [← Real.exp_sum,← Finset.sum_div,← Finset.mul_sum]

lemma gaussWeight_integrable {d:ℕ} {p:ℝ} (hp:0<p) :
    Integrable (gaussWeight (d:=d) p) := by
  have he : gaussWeight (d:=d) p = (fun x=>∏ i,gaussWeight1 p (x i)) := funext (gaussWeight_factor p)
  rw [he]
  have h : Integrable (gaussWeight1 p) := (gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp)
  simpa [volume_pi] using Integrable.fin_nat_prod (fun _i:Fin d=>h)

lemma gaussWeight_mass {d:ℕ} {p:ℝ} (hp:0<p) :
    ∫ x:HeatSpace d,gaussWeight p x=gaussWeightMass p d := by
  simp_rw [gaussWeight_factor]
  rw [integral_fintype_prod_volume_eq_pow (Fin d),gaussWeight1_mass hp,Fintype.card_fin]
  rfl

def centerSquare (p z:ℝ) : ℝ := z^2-p⁻¹

lemma centerSquare_integrable {p:ℝ} (hp:0<p) :
    Integrable (fun z=>centerSquare p z*gaussWeight1 p z) := by
  unfold centerSquare
  simp_rw [sub_mul]
  exact (gaussWeight1_integrable hp 2).sub
    ((gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp) |>.const_mul _)

lemma centerSquare_mean_zero {p:ℝ} (hp:0<p) :
    ∫ z,centerSquare p z*gaussWeight1 p z=0 := by
  unfold centerSquare
  simp_rw [sub_mul]
  rw [integral_sub (gaussWeight1_integrable hp 2)
    ((gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp) |>.const_mul _),
    integral_const_mul,gaussWeight1_second hp,gaussWeight1_mass hp]
  ring

lemma centerSquare_sq_integrable {p:ℝ} (hp:0<p) :
    Integrable (fun z=>centerSquare p z^2*gaussWeight1 p z) := by
  have he (z:ℝ) : centerSquare p z^2*gaussWeight1 p z=
      z^4*gaussWeight1 p z-(2*p⁻¹)*(z^2*gaussWeight1 p z)+(p⁻¹)^2*gaussWeight1 p z := by
    unfold centerSquare; ring
  simp_rw [he]
  exact ((gaussWeight1_integrable hp 4).sub ((gaussWeight1_integrable hp 2).const_mul _)).add
    ((gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp) |>.const_mul _)

lemma centerSquare_sq_mean {p:ℝ} (hp:0<p) :
    ∫ z,centerSquare p z^2*gaussWeight1 p z=2*(p⁻¹)^2*gaussWeightMass1 p := by
  have he (z:ℝ) : centerSquare p z^2*gaussWeight1 p z=
      z^4*gaussWeight1 p z-(2*p⁻¹)*(z^2*gaussWeight1 p z)+(p⁻¹)^2*gaussWeight1 p z := by
    unfold centerSquare; ring
  simp_rw [he]
  have h0 : Integrable (gaussWeight1 p) := (gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp)
  let F : ℝ→ℝ := fun z=>z^4*gaussWeight1 p z
  let G : ℝ→ℝ := fun z=>(2*p⁻¹)*(z^2*gaussWeight1 p z)
  let H : ℝ→ℝ := fun z=>(p⁻¹)^2*gaussWeight1 p z
  have hF : Integrable F := gaussWeight1_integrable hp 4
  have hG : Integrable G := (gaussWeight1_integrable hp 2).const_mul _
  have hH : Integrable H := h0.const_mul _
  change (∫ z:ℝ,F z-G z+H z)=_
  calc
    _ = (∫ z:ℝ,(F-G) z+H z) := rfl
    _ = (∫ z:ℝ,(F-G) z)+(∫ z:ℝ,H z) := integral_add (hF.sub hG) hH
    _ = (∫ z:ℝ,F z)-(∫ z:ℝ,G z)+(∫ z:ℝ,H z) := by rw [show (∫ z:ℝ,(F-G) z)=(∫ z:ℝ,F z-G z) from rfl,integral_sub hF hG]
    _ = _ := by
      dsimp [F,G,H]
      rw [integral_const_mul,integral_const_mul,gaussWeight1_fourth hp,gaussWeight1_second hp,gaussWeight1_mass hp]
      ring

lemma centeredCross_factor {d:ℕ} (p:ℝ) (i j:Fin d) (x:HeatSpace d) :
    centerSquare p (x i)*centerSquare p (x j)*gaussWeight p x=
      ∏ k,(if k=i then centerSquare p (x k) else 1)*
        (if k=j then centerSquare p (x k) else 1)*gaussWeight1 p (x k) := by
  rw [gaussWeight_factor,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp

lemma centeredCross_integrable {d:ℕ} {p:ℝ} (hp:0<p) (i j:Fin d) :
    Integrable (fun x:HeatSpace d=>centerSquare p (x i)*centerSquare p (x j)*gaussWeight p x) := by
  simp_rw [centeredCross_factor]
  have hh (k:Fin d) : Integrable (fun z=>(if k=i then centerSquare p z else 1)*
    (if k=j then centerSquare p z else 1)*gaussWeight1 p z) := by
    by_cases hki:k=i <;> by_cases hkj:k=j
    · simp only [if_pos hki,if_pos hkj,← pow_two]
      exact centerSquare_sq_integrable hp
    · simp only [if_pos hki,if_neg hkj,mul_one]
      exact centerSquare_integrable hp
    · simp only [if_neg hki,if_pos hkj,one_mul]
      exact centerSquare_integrable hp
    · simp only [if_neg hki,if_neg hkj,one_mul]
      simpa using gaussWeight1_integrable hp 0
  simpa [volume_pi] using Integrable.fin_nat_prod hh

lemma centeredCross_integral {d:ℕ} {p:ℝ} (hp:0<p) (i j:Fin d) :
    ∫ x:HeatSpace d,centerSquare p (x i)*centerSquare p (x j)*gaussWeight p x=
      if i=j then 2*(p⁻¹)^2*gaussWeightMass p d else 0 := by
  simp_rw [centeredCross_factor]
  rw [integral_fintype_prod_volume_eq_prod (Fin d) (fun k z=>(if k=i then centerSquare p z else 1)*
    (if k=j then centerSquare p z else 1)*gaussWeight1 p z)]
  by_cases hij:i=j
  · subst j
    simp only [if_pos rfl,if_true]
    have he (k:Fin d) : (∫ z:ℝ,(if k=i then centerSquare p z else 1)*(if k=i then centerSquare p z else 1)*gaussWeight1 p z)=
        if k=i then 2*(p⁻¹)^2*gaussWeightMass1 p else gaussWeightMass1 p := by
      by_cases hki:k=i
      · simp only [if_pos hki,← pow_two]
        exact centerSquare_sq_mean hp
      · simp [hki,gaussWeight1_mass hp]
    simp_rw [he]
    rw [← product_single_factor i,Finset.prod_const,Finset.card_univ,Fintype.card_fin,gaussWeightMass]
  · rw [if_neg hij]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hij,centerSquare_mean_zero hp]

lemma center_radius_sum {d:ℕ} (p:ℝ) (x:HeatSpace d) :
    radiusSq x-(d:ℝ)/p=∑ i,centerSquare p (x i) := by
  unfold radiusSq centerSquare
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]

lemma radius_variance_integrable {d:ℕ} {p:ℝ} (hp:0<p) :
    Integrable (fun x:HeatSpace d=>(radiusSq x-(d:ℝ)/p)^2*gaussWeight p x) := by
  simp_rw [center_radius_sum,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  exact integrable_finset_sum _ fun i _=>integrable_finset_sum _ fun j _=>centeredCross_integrable hp i j

theorem radius_variance_integral {d:ℕ} {p:ℝ} (hp:0<p) :
    ∫ x:HeatSpace d,(radiusSq x-(d:ℝ)/p)^2*gaussWeight p x=
      2*(d:ℝ)/p^2*gaussWeightMass p d := by
  simp_rw [center_radius_sum,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ fun j _=>centeredCross_integrable hp i j)]
  simp_rw [integral_finset_sum _ (fun j _=>centeredCross_integrable hp _ j),centeredCross_integral hp]
  have he (i:Fin d) : (∑ j:Fin d,if i=j then 2*(p⁻¹)^2*gaussWeightMass p d else 0)=
      2*(p⁻¹)^2*gaussWeightMass p d := by simp [eq_comm]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow]
  ring

end
end R245

-- FILE ActualGaussianLower
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000

def gaussianShell (d:ℕ) (p:ℝ) : Set (HeatSpace d) :=
  {x | abs (radiusSq x-(d:ℝ)/p) ≤ (4/p)*Real.sqrt d}

lemma gaussianShell_measurable (d:ℕ) (p:ℝ) :
    MeasurableSet (gaussianShell d p) := by
  unfold gaussianShell radiusSq
  exact measurableSet_le (by fun_prop) (by fun_prop)

def gaussEnergyMeasure (d:ℕ) (p:ℝ) : Measure (HeatSpace d) :=
  volume.withDensity (fun x=>ENNReal.ofReal (gaussWeight p x))

lemma gaussWeight_measurable {d:ℕ} (p:ℝ) : Measurable (gaussWeight (d:=d) p) := by
  unfold gaussWeight radiusSq
  fun_prop

lemma gaussEnergyMeasure_mass (d:ℕ) {p:ℝ} (hp:0<p) :
    gaussEnergyMeasure d p univ=ENNReal.ofReal (gaussWeightMass p d) := by
  rw [gaussEnergyMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gaussWeight_integrable hp) (Eventually.of_forall fun _=>(Real.exp_pos _).le),
    gaussWeight_mass hp]

lemma gaussEnergyMeasure_bad (d:ℕ) (hd:0<d) {p:ℝ} (hp:0<p) :
    gaussEnergyMeasure d p (gaussianShell d p)ᶜ≤
      ENNReal.ofReal (gaussWeightMass p d/8) := by
  let S:=gaussianShell d p
  let K:=p^2/(16*(d:ℝ))
  have hK : 0≤K := by dsimp [K]; positivity
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  rw [gaussEnergyMeasure,withDensity_apply _ (gaussianShell_measurable d p).compl,
    ← lintegral_indicator (gaussianShell_measurable d p).compl]
  have hmono : (∫⁻ x:HeatSpace d,Sᶜ.indicator (fun x=>ENNReal.ofReal (gaussWeight p x)) x) ≤
    ∫⁻ x:HeatSpace d,ENNReal.ofReal (K*((radiusSq x-(d:ℝ)/p)^2*gaussWeight p x)) := by
    apply lintegral_mono
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_notMem (show x∉Sᶜ from by simpa using hx)]; exact zero_le _
    · rw [indicator_of_mem (mem_compl hx)]
      have hdev : (4/p)*Real.sqrt d < abs (radiusSq x-(d:ℝ)/p) := lt_of_not_ge hx
      have hsq := pow_le_pow_left₀ (by positivity : 0≤(4/p)*Real.sqrt d) hdev.le 2
      rw [mul_pow,Real.sq_sqrt hdR.le,sq_abs] at hsq
      have h1 : 1≤K*(radiusSq x-(d:ℝ)/p)^2 := by
        dsimp [K]
        have he : (4/p)^2*(d:ℝ)=16*d/p^2 := by ring
        rw [he] at hsq
        have hn : 0<16*(d:ℝ) := by positivity
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hn).2
        have hs := (div_le_iff₀ (sq_pos_of_pos hp)).1 hsq
        ring_nf at hs ⊢
        linarith
      apply ENNReal.ofReal_le_ofReal
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  change _≤_ at hmono
  refine hmono.trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((radius_variance_integrable (d:=d) hp).const_mul K)
    (Eventually.of_forall fun x=>mul_nonneg hK (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)),integral_const_mul,radius_variance_integral hp]
  congr 1
  dsimp [K]
  field_simp [ne_of_gt hp,ne_of_gt hdR]
  <;> ring

theorem gaussEnergyMeasure_shell (d:ℕ) (hd:0<d) {p:ℝ} (hp:0<p) :
    ENNReal.ofReal ((7/8:ℝ)*gaussWeightMass p d)≤gaussEnergyMeasure d p (gaussianShell d p) := by
  let μ:=gaussEnergyMeasure d p
  let S:=gaussianShell d p
  have hmass:=gaussEnergyMeasure_mass d hp
  have hbad:=gaussEnergyMeasure_bad d hd hp
  have hsum : μ S+μ Sᶜ=μ univ:=measure_add_measure_compl (gaussianShell_measurable d p)
  have htop : μ univ≠⊤ := by change gaussEnergyMeasure d p univ≠⊤; rw [hmass]; exact ENNReal.ofReal_ne_top
  have hSfin := ne_top_of_le_ne_top htop (measure_mono (subset_univ S))
  have hBfin := ne_top_of_le_ne_top htop (measure_mono (subset_univ Sᶜ))
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hSfin hBfin,hmass,ENNReal.toReal_ofReal (gaussWeightMass_pos hp d).le] at hr
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  rw [ENNReal.toReal_ofReal (by have := gaussWeightMass_pos hp d; positivity)] at hb
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hSfin).1
  rw [ENNReal.toReal_ofReal (by have := gaussWeightMass_pos hp d; positivity)]
  change (μ Sᶜ).toReal≤_ at hb
  linarith

lemma gaussInput_energy (d:ℕ) {p:ℝ} (hp:0<p) :
    complexInputEnergy p (gaussInput d)=ENNReal.ofReal (gaussWeightMass p d) := by
  unfold complexInputEnergy
  have he (x:HeatSpace d) : ‖gaussInput d x‖ₑ^p=ENNReal.ofReal (gaussWeight p x) := by
    rw [← ofReal_norm,gaussInput_norm,ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le,← Real.exp_mul]
    unfold gaussWeight
    congr 1
    ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (gaussWeight_integrable hp)
    (Eventually.of_forall fun _=>(Real.exp_pos _).le),gaussWeight_mass hp]

lemma gaussInput_memLp (d:ℕ) {p:ℝ} (hp:0<p) :
    MemLp (gaussInput d) (ENNReal.ofReal p) volume := by
  refine ⟨(gaussInput_measurable d).aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_eLpNorm' (ne_of_gt (ENNReal.ofReal_pos.2 hp)) ENNReal.ofReal_ne_top,
    eLpNorm',ENNReal.toReal_ofReal hp.le]
  change (complexInputEnergy p (gaussInput d))^(1/p:ℝ)<⊤
  rw [gaussInput_energy d hp]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

def ratioIntegrand (d:ℕ) (p lam R t:ℝ) : ℝ :=
  Real.exp (exponent d p lam t R)*(R/(1+cParam lam*t)^2)

lemma ratioIntegrand_nonneg (d:ℕ) (p lam R t:ℝ) (hR:0≤R) :
    0≤ratioIntegrand d p lam R t := by unfold ratioIntegrand; positivity

lemma ratioIntegrand_intervalIntegrable (d:ℕ) (p lam R a b:ℝ) (hlam:0≤lam) (ha:0≤a) (hab:a≤b) :
    IntervalIntegrable (ratioIntegrand d p lam R) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  have htn:0≤t:=ha.trans ht.1
  have hc:=cParam_pos hlam
  have h1:0<1+2*t := by positivity
  have h2:0<1+cParam lam*t := by positivity
  have hE := (hasDerivAt_exponent (d:=(d:ℝ)) (p:=p) (lam:=lam) (t:=t) (R:=R) h1 h2).continuousAt
  exact ((Real.continuous_exp.continuousAt.comp hE).mul
    (continuousAt_const.div ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2) (pow_ne_zero 2 (ne_of_gt h2)))).continuousWithinAt

/-- Transfer a real actual Gaussian time-integral lower bound over a
positive-length subinterval to the actual L^p square density. -/
theorem square_gauss_from_ratio {d:ℕ} (p lam:ℝ) (x:HeatSpace d) (hp:0<p)
    (hlam:0<lam) {a b L:ℝ} (ha:0≤a) (hab:a≤b) (hL0:0≤L)
    (hL:L≤∫ t in a..b,ratioIntegrand d p lam (radiusSq x) t) :
    ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p := by
  have hi := ratioIntegrand_intervalIntegrable d p lam (radiusSq x) a b hlam.le ha hab
  have hI : IntervalIntegrable (ratioIntegrand d p lam (radiusSq x)) volume a b := hi
  have hR := radiusSq_nonneg x
  have hSet : Ioc a b⊆Ioi (0:ℝ) := fun t ht=>ha.trans_lt ht.1
  have hlow : ENNReal.ofReal (Real.exp (-radiusSq x))*ENNReal.ofReal L ≤
      ∫⁻ t in Ioi (0:ℝ),actualQ lam t (gaussInput d) x := by
    have hli : ENNReal.ofReal L ≤ ∫⁻ t in Ioc a b,ENNReal.ofReal (ratioIntegrand d p lam (radiusSq x) t) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.1 hI)
        (Eventually.of_forall fun t=>ratioIntegrand_nonneg d p lam _ t hR)]
      apply ENNReal.ofReal_le_ofReal
      rwa [← intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-radiusSq x))*
        (∫⁻ t in Ioc a b,ENNReal.ofReal (ratioIntegrand d p lam (radiusSq x) t)) := mul_le_mul_left' hli _
      _ = ∫⁻ t in Ioc a b,ENNReal.ofReal (Real.exp (-radiusSq x))*ENNReal.ofReal (ratioIntegrand d p lam (radiusSq x) t) := by
        rw [lintegral_const_mul _ (by unfold ratioIntegrand exponent; fun_prop)]
      _ ≤ ∫⁻ t in Ioc a b,actualQ lam t (gaussInput d) x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact actualQ_gauss_lower p lam t x (ha.trans_lt ht.1) hlam
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono hSet le_rfl) le_rfl
  unfold actualSquare
  rw [← ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
  have hh := ENNReal.rpow_le_rpow hlow (by positivity : 0≤p/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hL0 (by positivity),← Real.exp_mul] at hh
  have he : (-radiusSq x)*(p/2)= -p*radiusSq x/2 := by ring
  rw [he,mul_comm] at hh
  exact hh

/-- Gaussian shell integration and cancellation of its actual positive
Lp mass furnish the lower bound for every admissible operator constant. -/
theorem lower_of_shell_ratio {d:ℕ} (hd:0<d) {p lam L:ℝ} (hp:0<p) (hL0:0≤L)
    (hpoint:∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p)
    {C:ℝ≥0∞} (hC:heatAdmissible d p lam C) (hfin:C≠⊤) :
    (7/8:ℝ)*L^(p/2)≤C.toReal^p := by
  have htest := hC (gaussInput d) (gaussInput_memLp d hp)
  unfold squareOutputEnergy at htest
  rw [gaussInput_energy d hp] at htest
  let S:=gaussianShell d p
  have hmeas:=gaussianShell_measurable d p
  have hh : ENNReal.ofReal (L^(p/2))*gaussEnergyMeasure d p S≤
      ∫⁻ x:HeatSpace d,(actualSquare lam (gaussInput d) x)^p := by
    rw [gaussEnergyMeasure,withDensity_apply _ hmeas,← lintegral_const_mul _ ((gaussWeight_measurable p).ennreal_ofReal),
      ← lintegral_indicator hmeas]
    apply lintegral_mono
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]; exact hpoint x hx
    · rw [indicator_of_notMem hx]; exact zero_le _
  have hs := mul_le_mul_left' (gaussEnergyMeasure_shell d hd hp) (ENNReal.ofReal (L^(p/2)))
  have hfull := hs.trans (hh.trans htest)
  have htop : C^p*ENNReal.ofReal (gaussWeightMass p d)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hfin) ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono htop hfull
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hL0 _),
    ENNReal.toReal_ofReal (by have := gaussWeightMass_pos hp d; positivity),
    ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (gaussWeightMass_pos hp d).le] at hr
  apply le_of_mul_le_mul_right (a:=gaussWeightMass p d) _ (gaussWeightMass_pos hp d)
  simpa [mul_assoc,mul_comm,mul_left_comm] using hr

/-- Critical actual Gaussian lower theorem, not a shell-data premise. -/
theorem actual_critical_lower {p:ℝ} (hp1:1<p) (hp2:p<2) :
    ∃ c:ℝ,0<c∧∀ d:ℕ,64≤d→
      ENNReal.ofReal (c*(d:ℝ)^(1/4:ℝ))≤actualOpNorm d p (lambdaStar p) := by
  let lam:=lambdaStar p
  let c:=cParam lam
  let Cp:=c*(4/p)+c^2*(2/p)
  let ci:=Real.exp (-Cp)/(2*p*(1+c)^2)
  let co:=(7/8:ℝ)^(1/p)*Real.sqrt ci
  have hp:0<p:=by linarith
  have hla:=lambdaStar_pos hp1 hp2
  have hc:0<c:=cParam_pos hla.le
  have hci:0<ci:=by dsimp [ci]; positivity
  have hco:0<co:=by dsimp [co]; positivity
  refine ⟨co,hco,?_⟩
  intro d hd
  have hdR : (64:ℝ)≤d := by exact_mod_cast hd
  have hdpos : 0<d:=by omega
  have hdp : (0:ℝ)<d:=by exact_mod_cast hdpos
  let L:=ci*Real.sqrt d
  have hL:0≤L:=by dsimp [L]; positivity
  have hpoint : ∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p := by
    intro x hx
    apply square_gauss_from_ratio p lam x hp hla (a:=0) (b:=(d:ℝ)^(-(1/2:ℝ))) (by norm_num)
      (by positivity) hL
    exact critical_integral_lower hp1 hp2 hdR hx
  apply le_sInf
  intro C hC
  by_cases hfin:C=⊤
  · rw [hfin]; exact le_top
  · have h := lower_of_shell_ratio hdpos hp hL hpoint hC hfin
    have hreal := critical_ratio_lower hp hdp hci ENNReal.toReal_nonneg h
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal

theorem actual_supercritical_lower {p lam:ℝ} (hp1:1<p) (hp2:p<2) (hlam:lambdaStar p<lam) :
    ∃ c c':ℝ,0<c∧0<c'∧∃ D:ℕ,∀ d≥D,
      ENNReal.ofReal (c*Real.exp (c'*(d:ℝ)))≤actualOpNorm d p lam := by
  have hp:0<p:=by linarith
  have hla : 0<lam := (lambdaStar_pos hp1 hp2).trans hlam
  obtain ⟨t0,t1,α,D0,ht0,ht01,hα,hD0,hi⟩ := supercritical_integral_lower hp1 hp2 hlam
  let K:=(t1-t0)/(2*p*(1+cParam lam*t1)^2)
  have hcparam:=cParam_pos hla.le
  have hK:0<K:=by
    have ht1:=ht0.trans ht01
    dsimp [K]
    apply div_pos (sub_pos.mpr ht01)
    positivity
  let c:=(7/8:ℝ)^(1/p)*Real.sqrt K
  let c':=α/4
  refine ⟨c,c',by dsimp [c]; positivity,by dsimp [c']; positivity, Nat.ceil D0,?_⟩
  intro d hd
  have hD : D0≤(d:ℝ):=(Nat.le_ceil D0).trans (by exact_mod_cast hd)
  have hdpos : 0<d:=by have : (64:ℝ)≤d:=hD0.trans hD; exact_mod_cast (show (0:ℝ)<d by linarith)
  have hd1 : (1:ℝ)≤d:=by exact_mod_cast hdpos
  let L:=K*Real.exp ((α/2)*(d:ℝ))
  have hL:0≤L:=by dsimp [L]; positivity
  have hpoint : ∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p := by
    intro x hx
    apply square_gauss_from_ratio p lam x hp hla ht0.le ht01.le hL
    apply le_trans _ (hi d (radiusSq x) hD hx)
    have hh : (t1-t0)*(d:ℝ)/(2*p*(1+cParam lam*t1)^2)=K*d:=by dsimp [K]; ring
    rw [hh]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simpa [L] using le_mul_of_one_le_right hK.le hd1
  apply le_sInf
  intro C hC
  by_cases hf:C=⊤
  · rw [hf]; exact le_top
  · have h := lower_of_shell_ratio hdpos hp hL hpoint hC hf
    have hh := Real.rpow_le_rpow (by positivity : 0≤(7/8:ℝ)*L^(p/2)) h (by positivity : 0≤1/p)
    have he : ((7/8:ℝ)*L^(p/2))^(1/p)=c*Real.exp (c'*(d:ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL _),← Real.rpow_mul hL,
        show p/2*(1/p)=(1/2:ℝ) by field_simp [ne_of_gt hp]; ring]
      dsimp [L,c,c']
      rw [Real.mul_rpow hK.le (Real.exp_pos _).le,← Real.exp_mul]
      rw [← Real.sqrt_eq_rpow]
      rw [show α/2*(d:ℝ)*(1/2)=α/4*(d:ℝ) by ring]
      ring
    rw [he,← Real.rpow_mul ENNReal.toReal_nonneg,mul_one_div_cancel (ne_of_gt hp),Real.rpow_one] at hh
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal hh

end
end R245
#print axioms R245.actual_critical_lower
#print axioms R245.actual_supercritical_lower
#print axioms R245.actualQ_gauss_exact
#print axioms R245.gaussEnergyMeasure_shell
