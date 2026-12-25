import Gilbert.Centered
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped BigOperators RealInnerProductSpace ENNReal NNReal
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2200000

abbrev γ : Measure ℝ := gaussianReal 0 1

def gaussianSpace (d:ℕ) : Measure (Space d) :=
  (Measure.pi (fun _ : Fin d=>γ)).map (WithLp.equiv 2 (Fin d→ℝ)).symm

def coordEquiv (d:ℕ) : (Fin d→ℝ) ≃ᵐ Space d :=
  (EuclideanSpace.measurableEquiv (Fin d)).symm

lemma coordEquiv_apply (d:ℕ) (x:Fin d→ℝ) (i:Fin d) :
    coordEquiv d x i=x i := rfl

instance (d:ℕ) : IsProbabilityMeasure (gaussianSpace d) := by
  unfold gaussianSpace
  exact isProbabilityMeasure_map (coordEquiv d).measurable.aemeasurable

/-- Actual product Gaussian integral on Euclidean space. -/
theorem gaussian_prod {d:ℕ} {K:Type*} [RCLike K] (f:Fin d→ℝ→K)
    (hf:∀ i,Measurable (f i)) :
    (∫ x:Space d, ∏ i,f i (x i) ∂gaussianSpace d)=∏ i,∫ t, f i t ∂γ := by
  change (∫ x, (∏ i,f i (x i)) ∂Measure.map (coordEquiv d) (Measure.pi (fun _=>γ)))=_
  rw [integral_map (coordEquiv d).measurable.aemeasurable (by
    exact (Finset.measurable_prod _ fun i _=>(hf i).comp (by fun_prop)).aestronglyMeasurable)]
  simp only [coordEquiv_apply]
  exact integral_fintype_prod_eq_prod _ _

/-- Actual product Gaussian integrability on Euclidean space. -/
theorem gaussian_prod_integrable {d:ℕ} {K:Type*} [RCLike K] (f:Fin d→ℝ→K)
    (hf:∀ i,Integrable (f i) γ) :
    Integrable (fun x:Space d=>∏ i,f i (x i)) (gaussianSpace d) := by
  change Integrable _ (Measure.map (coordEquiv d) (Measure.pi (fun _=>γ)))
  rw [(coordEquiv d).measurableEmbedding.integrable_map_iff]
  simp only [Function.comp_def,coordEquiv_apply]
  exact Integrable.fintype_prod hf

theorem gaussian_char {d:ℕ} (u:Space d) :
    charFun (gaussianSpace d) u=Complex.exp (((-(‖u‖^2)/2:ℝ):ℂ)) := by
  rw [charFun_apply]
  have h (x:Space d) : Complex.exp ((inner ℝ x u:ℝ)*Complex.I)=
    ∏ i,Complex.exp ((u i*x i:ℝ)*Complex.I) := by
      rw [←Complex.exp_sum]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct,star_trivial,Complex.ofReal_sum,Finset.sum_mul]
      rfl
  simp_rw [h]
  rw [gaussian_prod (fun i x => Complex.exp ((u i*x:ℝ)*Complex.I)) (by intro i; fun_prop)]
  have H (i:Fin d) : (∫ x,Complex.exp ((u i*x:ℝ)*Complex.I) ∂γ)=Complex.exp (-((u i:ℝ):ℂ)^2/2) := by
    change (∫ x,Complex.exp ((u i*x:ℝ)*Complex.I) ∂gaussianReal 0 1)=_
    simp_rw [Complex.ofReal_mul]
    rw [←charFun_apply_real,charFun_gaussianReal]
    simp
    ring
  simp_rw [H]
  rw [←Complex.exp_sum]
  congr 1
  have hnorm : ‖u‖^2=∑ i,(u i)^2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs,sq_abs]
  rw [hnorm,←Finset.sum_div,Finset.sum_neg_distrib]
  push_cast; rfl

/-- Rotation-invariance of the genuine d-dimensional Gaussian measure,
proved from its actual Fourier characteristic function. -/
theorem gaussian_rotation {d:ℕ} (T:Space d≃ₗᵢ[ℝ] Space d) :
    (gaussianSpace d).map T=gaussianSpace d := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply,integral_map T.continuous.measurable.aemeasurable (by fun_prop)]
  have h (x:Space d) : inner ℝ (T x) u=inner ℝ x (T.symm u) := by
    rw [←T.inner_map_map x (T.symm u),T.apply_symm_apply]
  simp_rw [h]
  rw [←charFun_apply,gaussian_char,gaussian_char,T.symm.norm_map]

/-- Standard one-dimensional Gaussian square moment, from mean/variance. -/
lemma gaussian_square : ∫ x:ℝ,x^2 ∂γ=1 := by
  have V := variance_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id.aemeasurable] at V
  simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at V
  exact V

lemma gaussian_sq_int : Integrable (fun x:ℝ=>x^2) γ := by
  have H : MemLp id 2 γ := memLp_id_gaussianReal (μ:=0) (v:=1) 2
  simpa [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm H.aestronglyMeasurable).mp H

def capMass (t:ℝ) : ℝ := γ.real (Ici t)
def capSecond (t:ℝ) : ℝ := ∫ x in Ici t,x^2 ∂γ

lemma capMass_nonneg (t:ℝ) : 0 ≤ capMass t := measureReal_nonneg
lemma capSecond_nonneg (t:ℝ) : 0 ≤ capSecond t := integral_nonneg fun _=>sq_nonneg _
lemma capMass_le_one (t:ℝ) : capMass t ≤ 1 := by
  exact (measureReal_mono (subset_univ _) (by simp)).trans_eq (by simp)
lemma capMass_pos (t:ℝ) : 0 < capMass t := by
  have H : 0 < γ (Ioo t (t+1)) := by
    rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0)≠0)]
    apply ENNReal.ofReal_pos.mpr
    have hnon : 0 ≤ᵐ[(volume:Measure ℝ).restrict (Ioo t (t+1))] gaussianPDFReal 0 1 :=
      Eventually.of_forall (gaussianPDFReal_nonneg _ _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnon (integrable_gaussianPDFReal 0 1).integrableOn]
    have hs : Function.support (gaussianPDFReal 0 1)=univ := by
      ext x; simp only [Function.mem_support,Set.mem_univ,iff_true]
      exact (gaussianPDFReal_pos 0 1 x (by norm_num)).ne'
    rw [hs,univ_inter,Real.volume_Ioo]
    simp
  have hlt := H.trans_le (measure_mono (show Ioo t (t+1)⊆Ici t from fun x hx=>hx.1.le))
  exact ENNReal.toReal_pos hlt.ne' (measure_ne_top _ _)

end GS.JointUpper
