import R369.ActualConstants
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

/-- The standard circular complex Gaussian is the 2d-dimensional genuine
real standard Gaussian under realification and scaling by 1/√2. -/
def complexGaussianExpectedNorm (d:ℕ):ℝ:=
  ∫ x:Space (2*d),‖((Real.sqrt 2)⁻¹:ℝ) • complexRealIso d x‖ ∂gaussCoeff (2*d)

lemma complex_gaussNorm_scale (d:ℕ):
    complexGaussianExpectedNorm d=(Real.sqrt 2)⁻¹*gaussExpectedNorm (2*d):=by
  unfold complexGaussianExpectedNorm gaussExpectedNorm
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),(complexRealIso d).norm_map]
  rw [integral_const_mul]

theorem complex_gaussNorm_gamma {d:ℕ} (hd:0<d):
    complexGaussianExpectedNorm d=Real.Gamma ((d:ℝ)+1/2)/Real.Gamma (d:ℝ):=by
  rw [complex_gaussNorm_scale,gaussExpectedNorm_gamma (by omega:0<2*d)]
  push_cast
  rw [show (2*(d:ℝ)+1)/2=(d:ℝ)+1/2 by ring,show 2*(d:ℝ)/2=(d:ℝ) by ring]
  field_simp [(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']
  
lemma real_gaussNorm_one:gaussExpectedNorm 1=R369.cReal:=by
  rw [gaussExpectedNorm_gamma (by norm_num:0<1)]
  unfold R369.cReal
  norm_num [Real.Gamma_one,Real.Gamma_one_half_eq]

lemma complex_gaussNorm_one:complexGaussianExpectedNorm 1=R369.cComplex:=by
  rw [complex_gaussNorm_gamma (by norm_num:0<1)]
  unfold R369.cComplex
  have h:=Real.Gamma_add_one (by norm_num: (1/2:ℝ)≠0)
  rw [Nat.cast_one,show (1:ℝ)+1/2=1/2+1 by ring,h,Real.Gamma_one,div_one,Real.Gamma_one_half_eq]
  ring

lemma complex_mu_formula_exact {d:ℕ} (hd:0<d):
    (complexLaw d hd).μ=R369.cComplex/complexGaussianExpectedNorm d:=by
  rw [complexLaw_mu_formula,complex_gaussNorm_scale]
  field_simp [(gaussExpectedNorm_pos (by omega:0<2*d)).ne',(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']
  ring

theorem real_mu_limit:
    Tendsto (fun n:ℕ=>Real.sqrt ((n+1:ℕ):ℝ)*(realLaw (n+1) (by omega)).μ) atTop (𝓝 R369.cReal):=by
  have H:=gaussNorm_ratio_tendsto.comp (tendsto_add_atTop_nat 1)
  have hT:Tendsto (fun n:ℕ=>R369.cReal/(gaussExpectedNorm (n+1)/Real.sqrt ((n+1:ℕ):ℝ))) atTop (𝓝 R369.cReal):=by
    simpa only [div_one] using (tendsto_const_nhds.div H one_ne_zero)
  apply hT.congr
  intro n
  rw [realLaw_mu_formula]
  field_simp [(gaussExpectedNorm_pos (by omega:0<n+1)).ne',(Real.sqrt_pos.mpr (by positivity:0<((n+1:ℕ):ℝ))).ne']
  ring

theorem complex_mu_limit:
    Tendsto (fun n:ℕ=>Real.sqrt ((n+1:ℕ):ℝ)*(complexLaw (n+1) (by omega)).μ) atTop (𝓝 R369.cComplex):=by
  have hD:Tendsto (fun n:ℕ=>2*(n+1)) atTop atTop:=by
    exact tendsto_atTop_mono (show ∀ n:ℕ,id n≤2*(n+1) from fun n=>by change n≤2*(n+1);omega) tendsto_id
  have H:=gaussNorm_ratio_tendsto.comp hD
  have hT:Tendsto (fun n:ℕ=>R369.cComplex/(gaussExpectedNorm (2*(n+1))/Real.sqrt ((2*(n+1):ℕ):ℝ))) atTop (𝓝 R369.cComplex):=by
    simpa only [div_one] using (tendsto_const_nhds.div H one_ne_zero)
  apply hT.congr
  intro n
  rw [complexLaw_mu_formula]
  push_cast
  rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
  field_simp [(gaussExpectedNorm_pos (by omega:0<2*(n+1))).ne',(Real.sqrt_pos.mpr (by positivity:0<((n+1:ℕ):ℝ))).ne',
    (Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']
  ring

end
end R369.Actual
