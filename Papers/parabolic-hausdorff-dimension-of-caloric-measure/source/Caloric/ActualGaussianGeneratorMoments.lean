import Caloric.ActualOrdinaryDifferential
import Caloric.ActualWienerProduct
import Caloric.ActualAnchorScale
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Physical generator-Δ Wiener unit-time Gaussian moments, in actual
Euclidean coordinates. The time coordinate of the spatial increment
is zero; its covariance is exactly 2I, derived from the actual
coordinate path law and independence. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric

def bgGaussianCoord {n : ℕ} (i : Fin n) (p : SpatialPath n) : ℝ :=
  √(2:ℝ) * p 1 i

theorem bgGaussianCoord_continuous {n : ℕ} (i : Fin n) :
    Continuous (bgGaussianCoord i) :=
  continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).comp
    (continuous_eval_const 1))

theorem bgGaussianCoord_memLp {n : ℕ} (i : Fin n) (k : ℝ≥0) :
    MemLp (bgGaussianCoord i) k (wienerMeasure n) := by
  have h := (scalar_wiener_brownian n i).hasLaw_eval (1:ℝ≥0)
  have hLp : MemLp (fun p : SpatialPath n=>p 1 i) k (wienerMeasure n) :=
    h.memLp (memLp_id_gaussianReal k)
  exact hLp.const_mul (√(2:ℝ))

theorem bgGaussianCoord_integrable {n : ℕ} (i : Fin n) :
    Integrable (bgGaussianCoord i) (wienerMeasure n) :=
  memLp_one_iff_integrable.mp (bgGaussianCoord_memLp i 1)

theorem bgGaussianCoord_mean {n : ℕ} (i : Fin n) :
    (∫ p,bgGaussianCoord i p ∂wienerMeasure n)=0 := by
  unfold bgGaussianCoord
  rw [integral_const_mul, ((scalar_wiener_brownian n i).hasLaw_eval (1:ℝ≥0)).integral_eq]
  simp [integral_id_gaussianReal]

private theorem bgGaussian_scalar_square {n : ℕ} (i : Fin n) :
    (∫ p : SpatialPath n,(p 1 i)^2 ∂wienerMeasure n)=1 := by
  have h := (scalar_wiener_brownian n i).hasLaw_eval (1:ℝ≥0)
  have hμ : (∫ p : SpatialPath n,p 1 i∂wienerMeasure n)=0 := by
    rw [h.integral_eq,integral_id_gaussianReal]
  have hv := h.variance_eq
  rw [variance_eq_integral h.aemeasurable,hμ,variance_id_gaussianReal] at hv
  simpa using hv

theorem bgGaussianCoord_pair_moment {n : ℕ} (i j : Fin n) :
    (∫ p,bgGaussianCoord i p*bgGaussianCoord j p∂wienerMeasure n)=
      if i=j then 2 else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    simp only [if_true,bgGaussianCoord]
    have he : (fun p : SpatialPath n=>√(2:ℝ)*p 1 i*(√(2:ℝ)*p 1 i))=
        fun p=>2*(p 1 i)^2 := by
      funext p
      calc
        _=(√(2:ℝ))^2*(p 1 i)^2 := by ring
        _=2*(p 1 i)^2 := by rw [Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]
    rw [he,integral_const_mul,bgGaussian_scalar_square]
    norm_num
  · rw [if_neg hij]
    let F (q : RealPath) : ℝ := √(2:ℝ)*q 1
    have hF : Measurable F := measurable_const.mul (ContinuousMap.measurable_eval 1)
    have hI : iIndepFun (fun i : Fin n=>bgGaussianCoord i) (wienerMeasure n) := by
      exact (wienerLaw_actual n).independent.comp (fun _=>F) (fun _=>hF)
    rw [(hI.indepFun hij).integral_fun_mul_eq_mul_integral
      (bgGaussianCoord_continuous i).aestronglyMeasurable (bgGaussianCoord_continuous j).aestronglyMeasurable,
      bgGaussianCoord_mean,bgGaussianCoord_mean,zero_mul]

theorem bgGaussianCoord_pair_integrable {n : ℕ} (i j : Fin n) :
    Integrable (fun p=>bgGaussianCoord i p*bgGaussianCoord j p) (wienerMeasure n) := by
  have hi := (bgGaussianCoord_memLp i 2).integrable_norm_pow (p:=2) (by norm_num)
  have hj := (bgGaussianCoord_memLp j 2).integrable_norm_pow (p:=2) (by norm_num)
  apply (hi.add hj).mono' ((bgGaussianCoord_continuous i).mul
    (bgGaussianCoord_continuous j)).aestronglyMeasurable
  filter_upwards with p
  change ‖bgGaussianCoord i p * bgGaussianCoord j p‖≤
    ‖bgGaussianCoord i p‖^2+‖bgGaussianCoord j p‖^2
  rw [norm_mul]
  nlinarith [sq_nonneg (‖bgGaussianCoord i p‖-‖bgGaussianCoord j p‖),
    sq_nonneg ‖bgGaussianCoord i p‖,sq_nonneg ‖bgGaussianCoord j p‖]

def bgGaussianSpatial {n : ℕ} (p : SpatialPath n) : OrdinaryST n :=
  (√(2:ℝ) • p 1,0)

theorem bgGaussianSpatial_continuous (n : ℕ) :
    Continuous (@bgGaussianSpatial n) :=
  ((continuous_eval_const 1).const_smul (√(2:ℝ))).prodMk continuous_const

theorem bgGaussianSpatial_sum {n : ℕ} (p : SpatialPath n) :
    bgGaussianSpatial p=∑ i : Fin n,bgGaussianCoord i p • physSpaceDir n i := by
  apply Prod.ext
  · change √(2:ℝ) • p 1 = (∑ i : Fin n,bgGaussianCoord i p • physSpaceDir n i).1
    rw [Prod.fst_sum]
    have hh := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (√(2:ℝ) • p 1)
    simpa [bgGaussianCoord,physSpaceDir,EuclideanSpace.basisFun_repr] using hh.symm
  · rw [Prod.snd_sum]
    simp [bgGaussianSpatial,physSpaceDir]

theorem bgGaussianSpatial_integrable (n : ℕ) :
    Integrable (@bgGaussianSpatial n) (wienerMeasure n) := by
  rw [show (@bgGaussianSpatial n)=(fun p=>∑ i : Fin n,bgGaussianCoord i p • physSpaceDir n i) from
    funext bgGaussianSpatial_sum]
  exact integrable_finsetSum _ (fun i _=>(bgGaussianCoord_integrable i).smul_const _)

theorem bgGaussianSpatial_mean (n : ℕ) :
    (∫ p,bgGaussianSpatial p∂wienerMeasure n)=0 := by
  simp_rw [bgGaussianSpatial_sum]
  rw [integral_finsetSum _ (fun i _=>(bgGaussianCoord_integrable i).smul_const _)]
  simp [integral_smul_const,bgGaussianCoord_mean]

theorem bgGaussianSpatial_normSq {n : ℕ} (p : SpatialPath n) :
    ‖bgGaussianSpatial p‖^2=∑ i : Fin n,(bgGaussianCoord i p)^2 := by
  rw [bgGaussianSpatial,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _),EuclideanSpace.real_norm_sq_eq] <;> rfl

theorem bgGaussianSpatial_normSq_integrable (n : ℕ) :
    Integrable (fun p : SpatialPath n=>‖bgGaussianSpatial p‖^2) (wienerMeasure n) := by
  simp_rw [bgGaussianSpatial_normSq,pow_two]
  exact integrable_finsetSum _ (fun i _=>bgGaussianCoord_pair_integrable i i)

/-- Expected value of any actual continuous linear map on the
spatial Gaussian displacement vanishes. -/
theorem bgGaussianSpatial_linear_mean {n : ℕ} (L : OrdinaryST n→L[ℝ] ℝ) :
    (∫ p,L (bgGaussianSpatial p)∂wienerMeasure n)=0 := by
  rw [L.integral_comp_comm (bgGaussianSpatial_integrable n),bgGaussianSpatial_mean,map_zero]

/-- Actual bilinear expansion of the Gaussian second moment. -/
theorem bgGaussianSpatial_bilinear_expand {n : ℕ}
    (B : OrdinaryST n→L[ℝ] OrdinaryST n→L[ℝ] ℝ) (p : SpatialPath n) :
    B (bgGaussianSpatial p) (bgGaussianSpatial p)=
      ∑ i : Fin n,∑ j : Fin n,
        (B (physSpaceDir n j) (physSpaceDir n i))*
          (bgGaussianCoord i p*bgGaussianCoord j p) := by
  rw [bgGaussianSpatial_sum]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem bgGaussianSpatial_bilinear_integrable {n : ℕ}
    (B : OrdinaryST n→L[ℝ] OrdinaryST n→L[ℝ] ℝ) :
    Integrable (fun p=>B (bgGaussianSpatial p) (bgGaussianSpatial p)) (wienerMeasure n) := by
  simp_rw [bgGaussianSpatial_bilinear_expand]
  exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>
    (bgGaussianCoord_pair_integrable i j).const_mul _))

theorem bgGaussianSpatial_bilinear_mean {n : ℕ}
    (B : OrdinaryST n→L[ℝ] OrdinaryST n→L[ℝ] ℝ) :
    (∫ p,B (bgGaussianSpatial p) (bgGaussianSpatial p)∂wienerMeasure n)=
      2*∑ i : Fin n,B (physSpaceDir n i) (physSpaceDir n i) := by
  classical
  simp_rw [bgGaussianSpatial_bilinear_expand]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>
    (bgGaussianCoord_pair_integrable i j).const_mul _))]
  calc
    _=∑ i : Fin n,∑ j : Fin n,
        B (physSpaceDir n j) (physSpaceDir n i)*(if i=j then 2 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum _ (fun j _=>(bgGaussianCoord_pair_integrable i j).const_mul _)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul,bgGaussianCoord_pair_moment]
    _=∑ i : Fin n, B (physSpaceDir n i) (physSpaceDir n i)*2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [Ne.symm hji]
      · simp
    _=_ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring

theorem bgOrdinarySecond_hessian {n : ℕ}
    {w : OrdinaryST n→ℝ} (hw : ContDiff ℝ 2 w)
    (z : OrdinaryST n) (e : OrdinaryST n) :
    ordinarySecond e w z=fderiv ℝ (fderiv ℝ w) z e e := by
  unfold ordinarySecond ordinaryPartial
  have hd : DifferentiableAt ℝ (fderiv ℝ w) z :=
    (hw.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) z
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp

theorem bgGaussianSpatial_hessian_mean {n : ℕ}
    {w : OrdinaryST n→ℝ} (hw : ContDiff ℝ 2 w) (z : OrdinaryST n) :
    (∫ p,iteratedFDeriv ℝ 2 w z (fun _=>bgGaussianSpatial p)∂wienerMeasure n)=
      2*physLap w z := by
  simp_rw [iteratedFDeriv_two_apply,bgGaussianSpatial_bilinear_mean,
    ←bgOrdinarySecond_hessian hw]
  rfl

#print axioms bgGaussianCoord_pair_moment
#print axioms bgGaussianSpatial_hessian_mean

end Caloric.Actual
