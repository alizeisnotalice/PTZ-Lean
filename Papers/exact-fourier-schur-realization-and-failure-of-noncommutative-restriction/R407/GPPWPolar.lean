import R407.GPPWTraceDual
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Hadamard
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]

/-- Diagonal embedding of the actual finite product C*-algebra. -/
def gppwDiagHom : (I→ℂ)→⋆ₐ[ℂ] Matrix I I ℂ where
  toFun:=Matrix.diagonal
  map_one':=Matrix.diagonal_one
  map_mul':=by intro a b;rw [Matrix.diagonal_mul_diagonal];rfl
  map_zero':=Matrix.diagonal_zero
  map_add':=by intro a b;exact (Matrix.diagonal_add a b).symm
  commutes':=by intro r;ext i j;by_cases hij:i=j <;> simp [Algebra.algebraMap_eq_smul_one,Matrix.diagonal_apply,hij,Matrix.one_apply]
  map_star':=by
    intro a;ext i j
    by_cases hij:i=j
    · subst j;simp [Matrix.diagonal_apply,Matrix.star_eq_conjTranspose]
    · simp [Matrix.diagonal_apply,Matrix.star_eq_conjTranspose,hij,Ne.symm hij]

lemma gppw_cfc_diagonal (x:I→ℝ) (f:ℝ→ℝ) (hf:Continuous f):
    cfc f (Matrix.diagonal (fun i=>(x i:ℂ)))=Matrix.diagonal (fun i=>(f (x i):ℂ)):=by
  let φ:=gppwDiagHom (I:=I)
  let a:I→ℂ:=fun i=>(x i:ℂ)
  have hφ:Continuous φ:=φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have ha:IsSelfAdjoint a:=by
    ext i
    simp [a]
  have ha' (i:I):IsSelfAdjoint (a i):=by change star (a i)=a i;simp [a]
  have hh:=φ.map_cfc f a hf.continuousOn hφ ha (ha.map φ)
  rw [cfc_map_pi (S:=ℂ) f a hf.continuousOn ha ha'] at hh
  change Matrix.diagonal (fun i=>cfc f (a i))=cfc f (Matrix.diagonal a) at hh
  rw [←hh]
  apply congrArg Matrix.diagonal
  funext i
  change cfc f (algebraMap ℝ ℂ (x i))=algebraMap ℝ ℂ (f (x i))
  exact cfc_algebraMap _ _

def gppwEigen (A:Matrix I I ℂ):I→ℝ:=(Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues
def gppwEigenU (A:Matrix I I ℂ):Matrix I I ℂ:=(Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary

lemma gppwEigen_nonneg (A:Matrix I I ℂ) (i:I):0≤gppwEigen A i:=(Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
lemma gppwEigenU_unitary (A:Matrix I I ℂ):star (gppwEigenU A)*gppwEigenU A=1:=
  unitary.star_mul_self_of_mem (SetLike.coe_mem (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary)
lemma gppwEigenU_unitary' (A:Matrix I I ℂ):gppwEigenU A*star (gppwEigenU A)=1:=
  unitary.mul_star_self_of_mem (SetLike.coe_mem (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary)
lemma gppwEigen_diag (A:Matrix I I ℂ):
    star (A*gppwEigenU A)*(A*gppwEigenU A)=Matrix.diagonal (fun i=>(gppwEigen A i:ℂ)):=by
  rw [StarMul.star_mul,mul_assoc (star (gppwEigenU A)),←mul_assoc (star A)]
  have hh:star A*A=gppwEigenU A*Matrix.diagonal (fun i=>(gppwEigen A i:ℂ))*star (gppwEigenU A):=
    (Matrix.posSemidef_conjTranspose_mul_self A).1.spectral_theorem
  rw [hh]
  calc
    _=(star (gppwEigenU A)*gppwEigenU A)*Matrix.diagonal (fun i=>(gppwEigen A i:ℂ))*(star (gppwEigenU A)*gppwEigenU A):=by noncomm_ring
    _=_:=by rw [gppwEigenU_unitary,one_mul,mul_one]

/-- Entire scalar family for nonzero singular values; zero spectral
columns are identically zero, including at complex exponents. -/
def gppwPolarFactor (t:ℝ) (z:ℂ):ℂ:=if t=0 then 0 else Complex.exp (((z-1)/2)*(Real.log t:ℂ))

lemma gppwPolarFactor_star (t:ℝ) (z:ℂ):
    star (gppwPolarFactor t (star z))=gppwPolarFactor t z:=by
  by_cases ht:t=0
  · simp [gppwPolarFactor,ht]
  · rw [gppwPolarFactor,if_neg ht,gppwPolarFactor,if_neg ht]
    change (starRingEnd ℂ) (Complex.exp (((starRingEnd ℂ z-1)/2)*(Real.log t:ℂ)))=_
    rw [←Complex.exp_conj]
    congr 1
    have h2:(starRingEnd ℂ) (2:ℂ)=2:=by
      rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
    simp [map_div₀,Complex.conj_ofReal,h2]

lemma gppwPolarFactor_diff (t:ℝ):Differentiable ℂ (gppwPolarFactor t):=by
  by_cases ht:t=0
  · have he:gppwPolarFactor t=fun _=>0:=by funext w;simp [gppwPolarFactor,ht]
    rw [he];exact differentiable_const _
  · have he:gppwPolarFactor t=fun w=>Complex.exp (((w-1)/2)*(Real.log t:ℂ)):=by funext w;simp [gppwPolarFactor,ht]
    rw [he]
    fun_prop

lemma gppwPolarFactor_norm (t:ℝ) (ht:0<t) (z:ℂ):
    ‖gppwPolarFactor t z‖=t^((z.re-1)/2):=by
  rw [gppwPolarFactor,if_neg ht.ne',Complex.norm_exp,Real.rpow_def_of_pos ht]
  congr 1
  simp [Complex.mul_re,Complex.div_re,Complex.normSq_apply]
  ring

def gppwPolarPower (A:Matrix I I ℂ) (z:ℂ):Matrix I I ℂ:=
  A*gppwEigenU A*Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) z)*star (gppwEigenU A)

def gppwPolarStar (A:Matrix I I ℂ) (z:ℂ):Matrix I I ℂ:=
  gppwEigenU A*Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) z)*star (gppwEigenU A)*star A

lemma gppwPolarStar_eq (A:Matrix I I ℂ) (z:ℂ):gppwPolarStar A z=star (gppwPolarPower A (star z)):=by
  unfold gppwPolarStar gppwPolarPower
  simp only [StarMul.star_mul,star_star,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  have he:star (fun i=>gppwPolarFactor (gppwEigen A i) (star z))=(fun i=>gppwPolarFactor (gppwEigen A i) z):=by
    funext i;exact gppwPolarFactor_star _ _
  rw [he]
  simp only [mul_assoc,Matrix.conjTranspose_conjTranspose]

lemma gppwEigen_zero_column (A:Matrix I I ℂ) (j:I) (hj:gppwEigen A j=0) (i:I):
    (A*gppwEigenU A) i j=0:=by
  have he:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M j j)) (gppwEigen_diag A)
  let M:=A*gppwEigenU A
  change Complex.re ((star M*M) j j)=(Matrix.diagonal (fun i=>(gppwEigen A i:ℂ)) j j).re at he
  rw [Matrix.diagonal_apply_eq,Complex.ofReal_re,hj,Matrix.mul_apply,Complex.re_sum] at he
  have hsum:∑ k:I,‖M k j‖^2=0:=by
    simp only [Matrix.star_apply,Complex.star_def,←Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he
    exact he
  have hi:‖(A*gppwEigenU A) i j‖^2=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)).mp hsum i (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

lemma gppwPolarPower_one (A:Matrix I I ℂ):gppwPolarPower A 1=A:=by
  unfold gppwPolarPower
  have h:A*gppwEigenU A*Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) 1)=A*gppwEigenU A:=by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hz:gppwEigen A j=0
    · rw [gppwEigen_zero_column A j hz i]
      simp
    · simp [gppwPolarFactor,hz]
  rw [h,mul_assoc,gppwEigenU_unitary',mul_one]

/-- Exact Schatten powers of the analytic family. -/
theorem gppwPolarPower_norm (A:Matrix I I ℂ) (z:ℂ) {q:ℝ} (hq:0<q) (hz:0<z.re):
    (finiteSchatten q (gppwPolarPower A z))^q=(finiteSchatten (q*z.re) A)^(q*z.re):=by
  let C:=A*gppwEigenU A*Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) z)
  have hC:star C*C=Matrix.diagonal (fun i=>(((gppwEigen A i)^z.re:ℝ):ℂ)):=by
    unfold C
    rw [StarMul.star_mul,mul_assoc,←mul_assoc (star (A*gppwEigenU A)),gppwEigen_diag]
    rw [←mul_assoc]
    simp only [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hz0:gppwEigen A i=0
    · simp [hz0,gppwPolarFactor,Real.zero_rpow hz.ne']
    · have hpos:0<gppwEigen A i:=lt_of_le_of_ne (gppwEigen_nonneg A i) (Ne.symm hz0)
      let d:=gppwPolarFactor (gppwEigen A i) z
      change star d*(gppwEigen A i:ℂ)*d=(_ :ℂ)
      rw [mul_comm (star d) (gppwEigen A i:ℂ),mul_assoc,Complex.star_def,
        ←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,gppwPolarFactor_norm _ hpos z]
      rw [←Complex.ofReal_mul]
      congr 1
      have hd:(gppwEigen A i^((z.re-1)/2))^2=gppwEigen A i^(z.re-1):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul hpos.le]
        congr 1
        push_cast
        ring
      rw [hd]
      calc
        _=gppwEigen A i^(1:ℝ)*gppwEigen A i^(z.re-1):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hpos,show 1+(z.re-1)=z.re by ring]
  change (finiteSchatten q (C*star (gppwEigenU A)))^q=_
  rw [finiteSchatten_unitary_right _ _ (by rw [star_star];exact gppwEigenU_unitary A) hq]
  rw [finiteSchatten_pow_trace _ hq,hC,gppw_cfc_diagonal _ _ (Real.continuous_rpow_const (by positivity))]
  rw [Matrix.trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re]
  unfold finiteSchatten
  let v:=∑ i:I, (gppwEigen A i)^(q*z.re/2)
  have hv:0≤v:=Finset.sum_nonneg fun i _=>Real.rpow_nonneg (gppwEigen_nonneg A i) _
  change (∑ i:I, ((gppwEigen A i)^z.re)^(q/2))=(v^(1/(q*z.re)))^(q*z.re)
  rw [←Real.rpow_mul hv,show 1/(q*z.re)*(q*z.re)=1 by field_simp,Real.rpow_one]
  dsimp[v]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Real.rpow_mul (gppwEigen_nonneg A i)]
  congr 1
  ring

#print axioms gppwPolarPower_norm
#print axioms gppwPolarPower_one
end
end R407
