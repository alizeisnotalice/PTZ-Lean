import R339.CSWZGaussianMatch
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def basisCoord {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(i:Fin d):E→L[ℝ]ℝ:=innerSL ℝ (b i)
lemma basisCoord_repr {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(i:Fin d)(x:E):
    basisCoord b i x=b.repr x i:=by
  rw [b.repr_apply_apply]
  rfl

lemma basis_norm_le_sum {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:E):‖x‖≤∑i,|basisCoord b i x|:=by
  calc
    ‖x‖=‖∑i,b.repr x i • b i‖:=congrArg norm (b.sum_repr x).symm
    _≤∑i,‖b.repr x i • b i‖:=norm_sum_le _ _
    _=_:=by simp only [norm_smul,Real.norm_eq_abs,b.orthonormal.1,mul_one,basisCoord_repr]

lemma finite_sum_cube_bound {d:ℕ}(a:Fin d→ℝ)(ha:∀i,0≤a i):
    (∑i,a i)^3≤(d:ℝ)^3*(∑i,a i^3):=by
  by_cases hd:d=0
  · subst d;simp
  have hN:(Finset.univ:Finset (Fin d)).Nonempty:=by
    exact ⟨⟨0,Nat.pos_of_ne_zero hd⟩,Finset.mem_univ _⟩
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image Finset.univ a hN
  have hsum:∑i,a i≤(d:ℝ)*a i:=by
    calc
      _≤∑_j:Fin d,a i:=Finset.sum_le_sum hmax
      _=_:=by simp
  calc
    _≤((d:ℝ)*a i)^3:=pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>ha _) hsum _
    _=(d:ℝ)^3*(a i)^3:=by ring
    _≤_:=mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i=>a i^3) (fun i _=>pow_nonneg (ha i) _) hi) (by positivity)

lemma basis_norm_cube_le {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:E):
    ‖x‖^3≤(d:ℝ)^3*(∑i,|basisCoord b i x|^3):=
  (pow_le_pow_left₀ (norm_nonneg _) (basis_norm_le_sum b x) _).trans (finite_sum_cube_bound _ (fun _=>abs_nonneg _))

lemma gaussian_norm_cube_integrable {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(μ:Measure E)[IsGaussian μ]:
    Integrable (fun x:E=>‖x‖^3) μ:=by
  have hI:∀i:Fin d,Integrable (fun x=>|basisCoord b i x|^3) μ:=by
    intro i
    have HM:=IsGaussian.memLp_dual μ (basisCoord b i) 3 (by norm_num)
    simpa [Real.norm_eq_abs] using HM.integrable_norm_pow' (p:=3)
  refine ((integrable_finset_sum Finset.univ (fun i _=>hI i)).const_mul ((d:ℝ)^3)).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact basis_norm_cube_le b x

def gaussianCubeConstant:ℝ:=∫x:ℝ,|x|^3 ∂gaussianReal 0 1
lemma gaussianCubeConstant_nonneg:0≤gaussianCubeConstant:=integral_nonneg fun _=>by positivity

lemma gaussian_real_cube (v:ℝ≥0):
    (∫x:ℝ,|x|^3 ∂gaussianReal 0 v)=gaussianCubeConstant*(Real.sqrt v)^3:=by
  have he:(gaussianReal 0 1).map (fun x:ℝ=>Real.sqrt v*x)=gaussianReal 0 v:=by
    rw [gaussianReal_map_const_mul]
    have H:(Real.sqrt (v:ℝ))^2=v:=Real.sq_sqrt (by positivity)
    congr 1 <;> simp [H]
    apply NNReal.eq
    simp [H]
  rw [←he,integral_map (by fun_prop) (f:=fun x:ℝ=>|x|^3) (by fun_prop)]
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,integral_const_mul]
  unfold gaussianCubeConstant
  ring

/-- Third absolute moment of a centered multivariate Gaussian
from actual coordinate marginal laws. The dimension-dependent
constant is deliberately not optimized for the inverse theorem. -/
theorem gaussian_vector_cube_bound {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(μ:Measure E)[IsGaussian μ]
    (v:Fin d→ℝ≥0)(hV:∀i,(μ.map (basisCoord b i))=gaussianReal 0 (v i))
    (R:ℝ)(hR:0≤R)(hVR:∀i,(v i:ℝ)≤R^2):
    (∫x:E,‖x‖^3 ∂μ)≤(d:ℝ)^4*gaussianCubeConstant*R^3:=by
  have hI:∀i:Fin d,Integrable (fun x=>|basisCoord b i x|^3) μ:=by
    intro i
    have HM:=IsGaussian.memLp_dual μ (basisCoord b i) 3 (by norm_num)
    simpa [Real.norm_eq_abs] using HM.integrable_norm_pow' (p:=3)
  have hCoord:∀i:Fin d,(∫x,|basisCoord b i x|^3 ∂μ)≤gaussianCubeConstant*R^3:=by
    intro i
    rw [←integral_map (f:=fun x:ℝ=>|x|^3) (by fun_prop : AEMeasurable (basisCoord b i) μ) (by fun_prop),hV,gaussian_real_cube]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by simpa [Real.sqrt_sq hR] using Real.sqrt_le_sqrt (hVR i)) _) gaussianCubeConstant_nonneg
  calc
    _≤∫x:E,(d:ℝ)^3*∑i,|basisCoord b i x|^3 ∂μ:=integral_mono (gaussian_norm_cube_integrable b μ) ((integrable_finset_sum Finset.univ (fun i _=>hI i)).const_mul _) (basis_norm_cube_le b)
    _=(d:ℝ)^3*∑i,∫x,|basisCoord b i x|^3 ∂μ:=by rw [integral_const_mul,integral_finset_sum _ (fun i _=>hI i)]
    _≤(d:ℝ)^3*∑_i:Fin d,gaussianCubeConstant*R^3:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hCoord i) (by positivity)
    _=_:=by simp;ring

end
end R339.CSWZ
