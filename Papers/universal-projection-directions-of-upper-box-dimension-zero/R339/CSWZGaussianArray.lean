import R339.CSWZGaussianQuadratic
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

structure FiniteArrayItem (I E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  support:Finset I
  weights:I→ℝ
  values:I→E
  radius:ℝ
  radius_nonneg:0≤radius
  weights_nonneg:∀i∈support,0≤weights i
  mass_one:∑i∈support,weights i=1
  centered_bound:∀i∈support,‖values i-finiteMean support weights values‖≤radius

def FiniteArrayItem.centered (A:FiniteArrayItem I E)(i:I):E:=A.values i-finiteMean A.support A.weights A.values
def FiniteArrayItem.law (A:FiniteArrayItem I E):Measure E:=finiteLaw A.support A.weights A.centered
def FiniteArrayItem.gauss (A:FiniteArrayItem I E):Measure E:=gaussianFinite A.support A.weights A.centered
def FiniteArrayItem.var (A:FiniteArrayItem I E)(L:E→L[ℝ]ℝ):ℝ:=∑i∈A.support,A.weights i*(L (A.centered i))^2
lemma FiniteArrayItem.var_nonneg (A:FiniteArrayItem I E)(L:E→L[ℝ]ℝ):0≤A.var L:=
  Finset.sum_nonneg fun i hi=>mul_nonneg (A.weights_nonneg i hi) (sq_nonneg _)

instance FiniteArrayItem.law_probability (A:FiniteArrayItem I E):IsProbabilityMeasure A.law:=
  finiteLaw_probability _ _ _ A.weights_nonneg A.mass_one
instance FiniteArrayItem.gauss_gaussian (A:FiniteArrayItem I E):IsGaussian A.gauss:=
  gaussianFinite_gaussian _ _ _
lemma FiniteArrayItem.gauss_projection (A:FiniteArrayItem I E)(L:E→L[ℝ]ℝ):
    A.gauss.map L=gaussianReal 0 (A.var L).toNNReal:=
  gaussianFinite_projection _ _ _ A.weights_nonneg L

lemma FiniteArrayItem.law_third_bound (A:FiniteArrayItem I E):
    (∫x:E,‖x‖^3 ∂A.law)≤A.radius^3:=by
  unfold FiniteArrayItem.law
  rw [integral_finiteLaw _ _ _ A.weights_nonneg]
  calc
    _≤∑i∈A.support,A.weights i*A.radius^3:=Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (A.centered_bound i hi) 3) (A.weights_nonneg i hi)
    _=_:=by rw [←Finset.sum_mul,A.mass_one,one_mul]

lemma FiniteArrayItem.gauss_third_bound {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(A:FiniteArrayItem I E):
    (∫x:E,‖x‖^3 ∂A.gauss)≤(d:ℝ)^4*gaussianCubeConstant*A.radius^3:=by
  refine gaussian_vector_cube_bound b A.gauss (fun i=>(A.var (basisCoord b i)).toNNReal)
    (fun i=>A.gauss_projection _) A.radius A.radius_nonneg ?_
  intro i
  rw [Real.coe_toNNReal _ (A.var_nonneg _)]
  unfold FiniteArrayItem.var
  calc
    _≤∑j∈A.support,A.weights j*A.radius^2:=by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (A.weights_nonneg j hj)
      have hC:|basisCoord b i (A.centered j)|≤A.radius:=by
        rw [basisCoord_repr,b.repr_apply_apply]
        calc
          _≤‖b i‖*‖A.centered j‖:=abs_real_inner_le_norm _ _
          _≤_:=by rw [b.orthonormal.1 i,one_mul];exact A.centered_bound j hj
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hC 2
    _=_:=by rw [←Finset.sum_mul,A.mass_one,one_mul]

def arrayLaw (l:List (FiniteArrayItem I E)):Measure E:=sumLaw (l.map FiniteArrayItem.law)
def arrayGaussian (l:List (FiniteArrayItem I E)):Measure E:=sumLaw (l.map FiniteArrayItem.gauss)

instance arrayLaw_probability (l:List (FiniteArrayItem I E)):IsProbabilityMeasure (arrayLaw l):=
  sumLaw_probability _ fun μ hμ=>by obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hμ;infer_instance
instance arrayGaussian_gaussian (l:List (FiniteArrayItem I E)):IsGaussian (arrayGaussian l):=by
  induction l with
  |nil=>simp [arrayGaussian,sumLaw];infer_instance
  |cons A l ih=>
    change IsGaussian (A.gauss∗arrayGaussian l)
    infer_instance

lemma arrayGaussian_projection (l:List (FiniteArrayItem I E))(L:E→L[ℝ]ℝ):
    (arrayGaussian l).map L=gaussianReal 0 ((l.map fun (A:FiniteArrayItem I E)=>A.var L).sum).toNNReal:=by
  induction l with
  |nil=>simp [arrayGaussian,sumLaw,Measure.map_dirac (by fun_prop:Measurable L),gaussianReal_zero_var]
  |cons A l ih=>
    change (A.gauss∗arrayGaussian l).map L=_
    rw [Measure.map_conv_continuousLinearMap L,A.gauss_projection,ih,gaussianReal_conv_gaussianReal,zero_add,List.map_cons,List.sum_cons]
    rw [Real.toNNReal_add (A.var_nonneg _) (List.sum_nonneg (by intro z hz;obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hz;exact B.var_nonneg _))]

/-- Quantitative actual finite-array Gaussian approximation with
arbitrary radii. No independent-identically-distributed premise:
each atom-weight law has its own covariance and the Gaussian
uses their exact sum. -/
theorem finite_array_gaussian_approx {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (l:List (FiniteArrayItem I E))(f:E→ℝ)(hf:ContDiff ℝ 3 f){M B:ℝ}
    (hM:∀x,‖iteratedFDeriv ℝ 3 f x‖≤M)(hB:∀x,|f x|≤B)(x:E):
    |(∫y,f (x+y) ∂arrayLaw l)-∫y,f (x+y) ∂arrayGaussian l|≤
      M/2*(1+(d:ℝ)^4*gaussianCubeConstant)*(l.map fun A=>A.radius^3).sum:=by
  let L:=l.map fun A=>(A.law,A.gauss)
  have hProb:∀p∈L,IsProbabilityMeasure p.1∧IsProbabilityMeasure p.2:=by
    intro p hp
    obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hp
    exact ⟨inferInstance,inferInstance⟩
  have hMom:∀p∈L,sameMoments₂ p.1 p.2:=by
    intro p hp
    obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hp
    exact finite_gaussian_match b A.support A.weights A.values A.weights_nonneg A.mass_one
  have h3:∀p∈L,Integrable (fun y:E=>‖y‖^3) p.1∧Integrable (fun y:E=>‖y‖^3) p.2:=by
    intro p hp
    obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hp
    exact ⟨finiteLaw_integrable _ _ _ _,gaussian_norm_cube_integrable b A.gauss⟩
  have H:=lindeberg_independent_sums L hProb hMom h3 f hf hM hB x
  simp only [L,List.map_map,Function.comp_def] at H
  refine H.trans ?_
  have M0:0≤M:=(norm_nonneg _).trans (hM 0)
  have hBound:∀A:FiniteArrayItem I E,M/2*((∫x:E,‖x‖^3 ∂A.law)+∫x:E,‖x‖^3 ∂A.gauss)≤
      (M/2*(1+(d:ℝ)^4*gaussianCubeConstant))*A.radius^3:=by
    intro A
    calc
      _≤M/2*(A.radius^3+(d:ℝ)^4*gaussianCubeConstant*A.radius^3):=mul_le_mul_of_nonneg_left
        (add_le_add A.law_third_bound (A.gauss_third_bound b)) (by positivity)
      _=_:=by ring
  have hSum:∀l':List (FiniteArrayItem I E),
      (l'.map fun A=>M/2*((∫x:E,‖x‖^3 ∂A.law)+∫x:E,‖x‖^3 ∂A.gauss)).sum≤
      (l'.map fun A=>(M/2*(1+(d:ℝ)^4*gaussianCubeConstant))*A.radius^3).sum:=by
    intro l'
    induction l' with
    |nil=>simp
    |cons A l' ih=>simp only [List.map_cons,List.sum_cons];exact add_le_add (hBound A) ih
  calc
    _≤_:=hSum l
    _=_:=List.sum_map_mul_left l (fun A=>A.radius^3) _
end
end R339.CSWZ
