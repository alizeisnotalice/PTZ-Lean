import R369.ActualComplexSphere
import R369.ActualCovariance
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

/-- Convenience carrier for the concrete real and complex sphere laws
constructed below. The final theorems instantiate these actual measures;
none of these moment statements is assumed in a published endpoint. -/
structure SphereLaw (𝕜:Type*) [RCLike 𝕜] (d:ℕ) where
  D:ℕ
  hD:0<D
  sample:UnitSphere D→Euc 𝕜 d
  sample_cont:Continuous sample
  sample_norm:∀ u,‖sample u‖=1
  μ:ℝ
  μ_pos:0<μ
  first_moment:∀ v:Euc 𝕜 d,(∫ u:UnitSphere D,‖inner 𝕜 v (sample u)‖ ∂sphereProb D)=μ*‖v‖
  second_moment:∀ v:Euc 𝕜 d,(∫ u:UnitSphere D,‖inner 𝕜 v (sample u)‖^2 ∂sphereProb D)=‖v‖^2/(d:ℝ)

def realLaw (d:ℕ) (hd:0<d):SphereLaw ℝ d where
  D:=d
  hD:=hd
  sample:=Subtype.val
  sample_cont:=continuous_subtype_val
  sample_norm:=sphere_unit_norm
  μ:=angularProjectionMean (prefixOne d hd)
  μ_pos:=by rw [angularProjection_formula hd];exact div_pos (gaussExpectedNorm_pos (by norm_num)) (gaussExpectedNorm_pos hd)
  first_moment:=fun v=>by simpa [Real.norm_eq_abs] using sphere_scalar_first hd v
  second_moment:=fun v=>by simpa [Real.norm_eq_abs,sq_abs] using sphere_scalar_second hd v

def complexLaw (d:ℕ) (hd:0<d):SphereLaw ℂ d where
  D:=2*d
  hD:=by omega
  sample:=complexSphereDirection d
  sample_cont:=complexSphereDirection_continuous d
  sample_norm:=complexSphereDirection_norm
  μ:=angularProjectionMean (prefixTwo (2*d) (by omega))
  μ_pos:=by rw [angularProjection_formula (by omega)];exact div_pos (gaussExpectedNorm_pos (by norm_num)) (gaussExpectedNorm_pos (by omega))
  first_moment:=complexSphere_first hd
  second_moment:=complexSphere_second hd

lemma realLaw_mu_formula (d:ℕ) (hd:0<d):
    (realLaw d hd).μ=R369.cReal/gaussExpectedNorm d:=by
  change angularProjectionMean (prefixOne d hd)=_
  rw [angularProjection_formula hd,gaussExpectedNorm_gamma (by norm_num:0<1)]
  norm_num [R369.cReal,Real.Gamma_one,Real.Gamma_one_half_eq,Real.sqrt_div (by norm_num:0≤(2:ℝ))]

lemma complexLaw_mu_formula (d:ℕ) (hd:0<d):
    (complexLaw d hd).μ=Real.sqrt 2*R369.cComplex/gaussExpectedNorm (2*d):=by
  change angularProjectionMean (prefixTwo (2*d) (by omega))=_
  rw [angularProjection_formula (by omega),gaussExpectedNorm_gamma (by norm_num:0<2)]
  have hG:Real.Gamma (3/2)=Real.sqrt Real.pi/2:=by
    rw [show (3/2:ℝ)=1/2+1 by ring,Real.Gamma_add_one (by norm_num: (1/2:ℝ)≠0),Real.Gamma_one_half_eq]
    ring
  norm_num [R369.cComplex,Real.Gamma_one,hG]

variable {𝕜:Type*} [RCLike 𝕜] {d:ℕ}
lemma SphereLaw.integrable (A:SphereLaw 𝕜 d) {f:UnitSphere A.D→ℝ} (hf:Continuous f):
    Integrable f (sphereProb A.D):=probability_sphere_integrable A.hD hf

lemma gaussExpectedNorm_second (d:ℕ):
    (∫ x:Space d,‖x‖^2 ∂gaussCoeff d)=(d:ℝ):=by
  have hE (x:Space d):‖x‖^2=∑ i:Fin d,(x i)^2:=by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
    simp [Real.norm_eq_abs,sq_abs]
  simp_rw [hE]
  have hI (i:Fin d):Integrable (fun x:Space d=>(x i)^2) (gaussCoeff d):=
    (gaussCoeff_coordinate d i).integrable_comp (sphereNormal_integrable_pow 2).aestronglyMeasurable |>.mpr (sphereNormal_integrable_pow 2)
  rw [integral_finset_sum _ (fun i _=>hI i)]
  have hE (i:Fin d):(∫ x:Space d,(x i)^2 ∂gaussCoeff d)=1:=by
    calc _=∫ x:ℝ,x^2 ∂Measure.map (fun x:Space d=>x i) (gaussCoeff d):=
          (integral_map (gaussCoeff_coordinate d i).measurable.aemeasurable ((continuous_id.pow 2).aestronglyMeasurable)).symm
      _=_:=by rw [(gaussCoeff_coordinate d i).map_eq,sphereNormal_second]
  simp_rw [hE,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem gaussExpectedNorm_le_sqrt (d:ℕ):gaussExpectedNorm d≤Real.sqrt (d:ℝ):=by
  letI:=gaussCoeff_probability d
  let A:=gaussExpectedNorm d
  have hA:0≤A:=integral_nonneg (fun x=>norm_nonneg _)
  have H:=integral_nonneg (μ:=gaussCoeff d) (fun x:Space d=>sq_nonneg (‖x‖-A))
  have he:(fun x:Space d=>(‖x‖-A)^2)=fun x=>‖x‖^2-2*A*‖x‖+A^2:=by funext x;ring
  rw [he] at H
  let f1:=fun x:Space d=>‖x‖^2
  let f2:=fun x:Space d=>2*A*‖x‖
  change 0≤∫ x,(f1-f2) x+A^2 ∂gaussCoeff d at H
  rw [integral_add ((gaussCoeff_norm_sq_integrable d).sub ((gaussCoeff_norm_integrable d).const_mul _)) (integrable_const _)] at H
  change 0≤(∫ x,f1 x-f2 x ∂gaussCoeff d)+(∫ _:Space d,A^2 ∂gaussCoeff d) at H
  unfold f1 f2 at H
  rw [
    integral_sub (gaussCoeff_norm_sq_integrable d) ((gaussCoeff_norm_integrable d).const_mul _),integral_const_mul,integral_const,gaussExpectedNorm_second] at H
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at H
  change 0≤(d:ℝ)-2*A*A+A^2 at H
  apply (sq_le_sq₀ hA (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith

end
end R369.Actual
