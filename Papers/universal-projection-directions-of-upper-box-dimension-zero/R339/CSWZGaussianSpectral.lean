import R339.CSWZGaussianArray
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def FiniteArrayItem.covOp (A:FiniteArrayItem I E):E→ₗ[ℝ]E:=
  ∑i∈A.support,A.weights i • ((innerSL ℝ (A.centered i)).smulRight (A.centered i)).toLinearMap

def arrayCovOp (l:List (FiniteArrayItem I E)):E→ₗ[ℝ]E:=(l.map FiniteArrayItem.covOp).sum

lemma FiniteArrayItem.covOp_bilinear (A:FiniteArrayItem I E)(x y:E):
    inner ℝ x (A.covOp y)=∑i∈A.support,A.weights i*inner ℝ (A.centered i) x*inner ℝ (A.centered i) y:=by
  unfold FiniteArrayItem.covOp
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smulRight_apply,innerSL_apply,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_comm (A.centered i) x]
  ring

lemma FiniteArrayItem.covOp_symm (A:FiniteArrayItem I E):A.covOp.IsSymmetric:=by
  intro x y
  rw [real_inner_comm y (A.covOp x),A.covOp_bilinear,A.covOp_bilinear]
  exact Finset.sum_congr rfl fun i hi=>by ring

lemma FiniteArrayItem.covOp_quadratic (A:FiniteArrayItem I E)(x:E):
    inner ℝ x (A.covOp x)=A.var (innerSL ℝ x):=by
  rw [A.covOp_bilinear]
  unfold FiniteArrayItem.var
  apply Finset.sum_congr rfl
  intro i hi
  rw [innerSL_apply,real_inner_comm x (A.centered i)]
  ring

lemma arrayCovOp_quadratic (l:List (FiniteArrayItem I E))(x:E):
    inner ℝ x (arrayCovOp l x)=(l.map fun (A:FiniteArrayItem I E)=>A.var (innerSL ℝ x)).sum:=by
  induction l with
  |nil=>simp [arrayCovOp]
  |cons A l ih=>
    change inner ℝ x ((A.covOp+arrayCovOp l) x)=_
    rw [LinearMap.add_apply,inner_add_right,A.covOp_quadratic,ih,List.map_cons,List.sum_cons]
lemma arrayCovOp_symm (l:List (FiniteArrayItem I E)):(arrayCovOp l).IsSymmetric:=by
  induction l with
  |nil=>intro x y;simp [arrayCovOp]
  |cons A l ih=>
    intro x y
    change inner ℝ ((A.covOp+arrayCovOp l) x) y=inner ℝ x ((A.covOp+arrayCovOp l) y)
    simp only [LinearMap.add_apply,inner_add_left,inner_add_right,A.covOp_symm x y,ih x y]

lemma arrayCovOp_nonneg (l:List (FiniteArrayItem I E))(x:E):0 ≤ inner ℝ x (arrayCovOp l x):=by
  rw [arrayCovOp_quadratic]
  apply List.sum_nonneg
  intro z hz
  obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hz
  exact A.var_nonneg _

variable [FiniteDimensional ℝ E] [CompleteSpace E]

def covBasis {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E)):OrthonormalBasis (Fin d) ℝ E:=
  (arrayCovOp_symm l).eigenvectorBasis hd
def covEigen {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E)):Fin d→ℝ:=
  (arrayCovOp_symm l).eigenvalues hd
lemma covEigen_nonneg {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(i:Fin d):
    0≤covEigen hd l i:=by
  have H:=arrayCovOp_nonneg l (covBasis hd l i)
  have he:arrayCovOp l (covBasis hd l i)=covEigen hd l i • covBasis hd l i:=(arrayCovOp_symm l).apply_eigenvectorBasis hd i
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,(covBasis hd l).orthonormal.1 i,one_pow,mul_one] at H
  exact H

lemma covSpectral_quadratic {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(x:E):
    inner ℝ x (arrayCovOp l x)=∑i,covEigen hd l i*(inner ℝ x (covBasis hd l i))^2:=by
  let b:=covBasis hd l
  have he:∀i,b.repr (arrayCovOp l x) i=covEigen hd l i*b.repr x i:=
    (arrayCovOp_symm l).eigenvectorBasis_apply_self_apply hd x
  calc
    _=inner ℝ x (∑i,b.repr (arrayCovOp l x) i • b i):=by rw [b.sum_repr]
    _=_:=by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_right,he,b.repr_apply_apply,real_inner_comm x (b i)]
      change _=covEigen hd l i*(inner ℝ x (b i))^2
      ring

lemma gaussian_measure_eq_of_dual_maps (μ ν:Measure E) [IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (h:∀L:E→L[ℝ]ℝ,μ.map L=ν.map L):μ=ν:=by
  apply Measure.ext_of_charFunDual
  funext L
  simp_rw [charFunDual_eq_charFun_map_one,h]

/-- Actual spectral diagonalization of the Gaussian law of the
finite-array replacement. The variances are the eigenvalues of
the true summed covariance operator, including zero eigenvalues. -/
theorem arrayGaussian_spectral {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E)):
    arrayGaussian l=gaussianFinite Finset.univ (covEigen hd l) (covBasis hd l):=by
  let b:=covBasis hd l
  let v:=covEigen hd l
  apply gaussian_measure_eq_of_dual_maps
  intro L
  rw [arrayGaussian_projection,gaussianFinite_projection _ _ _ (fun i _=>covEigen_nonneg hd l i)]
  let x: E:=(InnerProductSpace.toDual ℝ E).symm L
  have hL:innerSL ℝ x=L:=by
    ext y
    exact InnerProductSpace.toDual_symm_apply
  congr 2
  calc
    _=inner ℝ x (arrayCovOp l x):=by rw [arrayCovOp_quadratic,hL]
    _=∑i,v i*(inner ℝ x (b i))^2:=covSpectral_quadratic hd l x
    _=_:=by rw [←hL];rfl

end
end R339.CSWZ
