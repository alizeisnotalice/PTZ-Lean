import R339.CSWZGaussianSpectral
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set Complex
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

def basisAssemble {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:Fin d→ℝ):E:=∑i,x i • b i

lemma basisAssemble_continuous {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):Continuous (basisAssemble b):=by
  unfold basisAssemble
  fun_prop

lemma basisCoord_assemble {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:Fin d→ℝ)(i:Fin d):
    basisCoord b i (basisAssemble b x)=x i:=by
  rw [basisCoord_repr]
  unfold basisAssemble
  rw [b.sum_repr_symm (v:=(x:EuclideanSpace ℝ (Fin d))),b.repr.apply_symm_apply]

def gaussianProduct {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ):Measure E:=
  (Measure.pi fun i=>gaussianReal 0 (v i).toNNReal).map (basisAssemble b)

instance gaussianProduct_probability {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ):
    IsProbabilityMeasure (gaussianProduct b v):=by
  unfold gaussianProduct
  exact isProbabilityMeasure_map (basisAssemble_continuous b).measurable.aemeasurable

lemma gaussian_product_char {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(hv:∀i,0≤v i)(L:E→L[ℝ]ℝ):
    charFunDual (gaussianProduct b v) L=
      Complex.exp (-((∑i,v i*(L (b i))^2:ℝ):ℂ)/2):=by
  unfold gaussianProduct
  rw [charFunDual_apply,integral_map (by exact (basisAssemble_continuous b).measurable.aemeasurable) (by fun_prop)]
  have he:∀z:Fin d→ℝ,Complex.exp ((L (basisAssemble b z):ℂ)*Complex.I)=
      ∏i,Complex.exp ((z i*(L (b i)):ℝ)*Complex.I):=by
    intro z
    unfold basisAssemble
    simp only [map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
    rw [Complex.exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (Fin d) (fun i z=>Complex.exp ((z*(L (b i)):ℝ)*Complex.I))]
  have hfactor:∀i:Fin d,(∫z:ℝ,Complex.exp ((z*(L (b i)):ℝ)*Complex.I) ∂gaussianReal 0 (v i).toNNReal)=
      Complex.exp (-((v i*(L (b i))^2:ℝ):ℂ)/2):=by
    intro i
    have h:=charFun_gaussianReal (μ:=0) (v:=(v i).toNNReal) (L (b i))
    rw [charFun_apply] at h
    simp [Real.coe_toNNReal _ (hv i),mul_comm] at h
    simpa [Complex.ofReal_mul,Complex.ofReal_pow,mul_comm,neg_div] using h
  simp_rw [hfactor,←Complex.exp_sum]
  congr 1
  simp [Complex.ofReal_sum,Finset.sum_div,Finset.sum_neg_distrib,neg_div]

/-- The finite covariance Gaussian agrees exactly with a product
of independent one-dimensional Gaussians in any orthonormal
diagonal basis, by actual characteristic function uniqueness. -/
theorem gaussianFinite_product {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(hv:∀i,0≤v i):
    gaussianFinite Finset.univ v b=gaussianProduct b v:=by
  apply Measure.ext_of_charFunDual
  funext L
  rw [gaussian_product_char b v hv L,charFunDual_eq_charFun_map_one,gaussianFinite_projection _ _ _ (fun i _=>hv i),charFun_gaussianReal]
  simp [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _=>mul_nonneg (hv i) (sq_nonneg _)),neg_div]

/-- Genuine coordinate rectangle probabilities, including any
zero-variance coordinates and arbitrary measurable intervals. -/
theorem gaussianProduct_rectangle {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(s:Fin d→Set ℝ)
    (hs:∀i,MeasurableSet (s i)):
    gaussianProduct b v {x|∀i,basisCoord b i x∈s i}=∏i,gaussianReal 0 (v i).toNNReal (s i):=by
  have hM:MeasurableSet {x:E|∀i,basisCoord b i x∈s i}:=by
    have he:{x:E|∀i,basisCoord b i x∈s i}=⋂i,(basisCoord b i)⁻¹' s i:=by ext x;simp
    rw [he]
    exact MeasurableSet.iInter fun i=>(hs i).preimage (basisCoord b i).continuous.measurable
  unfold gaussianProduct
  rw [Measure.map_apply (basisAssemble_continuous b).measurable hM]
  have he:(basisAssemble b)⁻¹' {x:E|∀i,basisCoord b i x∈s i}=Set.pi Set.univ s:=by
    ext z
    simp [basisCoord_assemble,Set.mem_pi]
  rw [he,Measure.pi_pi]

end
end R339.CSWZ
