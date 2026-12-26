import AcuteSets.SurfaceSpeed
import AcuteSets.ActualGaussian
import Mathlib.Data.Real.Pi.Bounds

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Pointwise ENNReal NNReal Topology BigOperators
variable {n : ℕ}

instance standardGaussian_probability (n : ℕ) : IsProbabilityMeasure (standardGaussian n) := by
  unfold standardGaussian
  exact isProbabilityMeasure_map (coord n).symm.continuous.measurable.aemeasurable

/-- Exact real positive-half-line Gaussian primitive integral. -/
theorem gaussian_halfline_first :
    ∫ x : ℝ in Ioi 0,x*Real.exp (-(1/2:ℝ)*x^2)=1 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ=> -Real.exp (-(1/2:ℝ)*x^2))
      (x*Real.exp (-(1/2:ℝ)*x^2)) x := by
    convert (((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp).neg using 1
    ring
  have hlim : Tendsto (fun x : ℝ=> -Real.exp (-(1/2:ℝ)*x^2)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ)<0))
    simpa only [neg_zero] using hh.neg
  have hi := integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>hd x) hi.integrableOn hlim]
  norm_num

theorem gaussianReal_abs_integrable :
    Integrable (fun x : ℝ=>|x|) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ:=0) (v:=1) 1).integrable (by norm_num)
  simpa only [Real.norm_eq_abs,id_eq] using h.norm

theorem gaussianReal_square_integrable :
    Integrable (fun x : ℝ=>x^2) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ:=0) (v:=1) 2).integrable_sq
  simpa only [id_eq] using h

/-- Exact absolute first moment of the real standard Gaussian, not a
Cauchy–Schwarz relaxation of the requested <4/5 bound. -/
theorem gaussianReal_abs_moment :
    (∫ x : ℝ,|x| ∂gaussianReal 0 1)=2/(Real.sqrt (2*Real.pi)) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  have he : (fun x : ℝ=>gaussianPDFReal 0 1 x • |x|)=
      (fun x : ℝ=>(Real.sqrt (2*Real.pi))⁻¹*(|x| *Real.exp (-(1/2:ℝ)*|x|^2))) := by
    funext x
    rw [smul_eq_mul,gaussianPDFReal_def]
    simp only [NNReal.coe_one,mul_one,sub_zero,sq_abs]
    rw [show -x^2/2=-(1/2:ℝ)*x^2 by ring]
    ring
  rw [he,integral_const_mul,@integral_comp_abs (fun x : ℝ=>x*Real.exp (-(1/2:ℝ)*x^2)),gaussian_halfline_first,mul_one]
  ring

theorem gaussianReal_square_moment :
    (∫ x : ℝ,x^2 ∂gaussianReal 0 1)=1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal,sub_zero,NNReal.coe_one] at h
  exact h

theorem gaussianReal_abs_moment_lt :
    (∫ x : ℝ,|x| ∂gaussianReal 0 1)<4/5 := by
  rw [gaussianReal_abs_moment]
  have hpi : (25/4:ℝ)<2*Real.pi := by linarith [Real.pi_gt_d2]
  have hs := Real.sqrt_pos.2 (show 0<2*Real.pi by positivity)
  have hs2 := Real.sq_sqrt (show 0≤2*Real.pi by positivity)
  have hh : (5/2:ℝ)<Real.sqrt (2*Real.pi) := by
    by_contra! h
    have hbad := mul_le_mul h h hs.le (by norm_num : (0:ℝ)≤5/2)
    nlinarith
  apply (div_lt_iff₀ hs).mpr
  linarith

/-- Every unit-normal projection has exact Gaussian first absolute and
second moments, plus actual integrability on the same vector measure. -/
theorem standardGaussian_unit_moments {v : Point n} (hv : ‖v‖=1) :
    Integrable (fun x : Point n=>|⟪v,x⟫_ℝ|) (standardGaussian n) ∧
    Integrable (fun x : Point n=>⟪v,x⟫_ℝ^2) (standardGaussian n) ∧
    (∫ x,|⟪v,x⟫_ℝ| ∂standardGaussian n)=2/(Real.sqrt (2*Real.pi)) ∧
    (∫ x,⟪v,x⟫_ℝ^2 ∂standardGaussian n)=1 := by
  let f := fun x : Point n=>⟪v,x⟫_ℝ
  have hf : Continuous f := continuous_const.inner continuous_id
  have hmap := standardGaussian_unit_projection hv
  refine ⟨?_,?_,?_,?_⟩
  · apply (integrable_map_measure continuous_abs.aestronglyMeasurable hf.measurable.aemeasurable).mp
    rw [hmap]
    exact gaussianReal_abs_integrable
  · apply (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable hf.measurable.aemeasurable).mp
    rw [hmap]
    exact gaussianReal_square_integrable
  · rw [←integral_map hf.measurable.aemeasurable continuous_abs.aestronglyMeasurable,hmap,gaussianReal_abs_moment]
  · have hsq : Continuous (fun x : ℝ=>x^2) := continuous_id.pow 2
    rw [←integral_map hf.measurable.aemeasurable hsq.aestronglyMeasurable,hmap,gaussianReal_square_moment]

end AcuteSets
