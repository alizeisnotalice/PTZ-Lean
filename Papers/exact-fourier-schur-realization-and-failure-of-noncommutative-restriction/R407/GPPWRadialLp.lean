import R407.GPPWKestenMeasure
namespace R407
open scoped BigOperators InnerProductSpace
open MeasureTheory Finset Polynomial
noncomputable section

def gppwSeriesCoeffs (N:ℕ) (z:ℂ) : FreeRankTwo→₀ℂ :=
  ∑ n∈Finset.range N, (z^n/(gppwSqrt:ℂ)^n) • gppwRadialCoeffs n
def gppwSeriesEval (N:ℕ) (z:ℂ) (x:ℝ) : ℂ :=
  ∑ n∈Finset.range N, (z^n/(gppwSqrt:ℂ)^n)*(((gppwQ n).eval x : ℝ) : ℂ)
def gppwSeriesRe (N:ℕ) (z:ℂ) : ℝ[X] :=
  ∑ n∈Finset.range N,C ((z^n/(gppwSqrt:ℂ)^n).re)*gppwQ n
def gppwSeriesIm (N:ℕ) (z:ℂ) : ℝ[X] :=
  ∑ n∈Finset.range N,C ((z^n/(gppwSqrt:ℂ)^n).im)*gppwQ n

lemma gppwSeriesEval_re (N:ℕ) (z:ℂ) (x:ℝ) :
    (gppwSeriesEval N z x).re=(gppwSeriesRe N z).eval x := by
  simp [gppwSeriesEval,gppwSeriesRe,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    ← Complex.reCLM_apply,map_sum,eval_finset_sum]
  simp [Complex.reCLM_apply,Complex.mul_re]
lemma gppwSeriesEval_im (N:ℕ) (z:ℂ) (x:ℝ) :
    (gppwSeriesEval N z x).im=(gppwSeriesIm N z).eval x := by
  simp [gppwSeriesEval,gppwSeriesIm,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    ← Complex.imCLM_apply,map_sum,eval_finset_sum]
  simp [Complex.imCLM_apply,Complex.mul_im]

lemma gppwFourier_sum {I:Type*} (S:Finset I) (f:I→FreeRankTwo→₀ℂ) :
    fourierCoefficients (freePhaseSymbol Complex.I) (∑ i∈S,f i) =
    ∑ i∈S,fourierCoefficients (freePhaseSymbol Complex.I) (f i) := by
  ext t
  simp [fourierCoefficients_apply,Finsupp.finset_sum_apply,Finset.mul_sum]
lemma gppwFourier_smul (c:ℂ) (f:FreeRankTwo→₀ℂ) :
    fourierCoefficients (freePhaseSymbol Complex.I) (c•f) =
      c•fourierCoefficients (freePhaseSymbol Complex.I) f := by
  ext t
  simp [fourierCoefficients_apply,Finsupp.smul_apply]
  ring
lemma gppwSeries_phase (N:ℕ) (z:ℂ) :
    fourierCoefficients (freePhaseSymbol Complex.I) (gppwSeriesCoeffs N z) =
      gppwSeriesCoeffs N (Complex.I*z) := by
  unfold gppwSeriesCoeffs
  rw [gppwFourier_sum]
  simp_rw [gppwFourier_smul,gppwRadialCoeffs_phase,smul_smul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mul_pow]
  congr 1
  ring

lemma gppwSeriesOp (N:ℕ) (z:ℂ) :
    groupAlgebraOp (gppwSeriesCoeffs N z) =
      aeval gppwAdjacency (gppwSeriesRe N z)+
      Complex.I • (aeval gppwAdjacency (gppwSeriesIm N z)) := by
  unfold gppwSeriesCoeffs gppwSeriesRe gppwSeriesIm
  rw [gppwGroupOp_sum,map_sum,map_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [gppwGroupOp_smul,gppwRadialCoeffs_op,map_mul,map_mul,aeval_C,aeval_C,
    gppwQ_aeval,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,smul_mul_assoc,one_mul]
  let c := z^n/(gppwSqrt:ℂ)^n
  change c • gppwRadialOp n =
    (c.re:ℂ) • gppwRadialOp n + Complex.I • ((c.im:ℂ) • gppwRadialOp n)
  rw [smul_smul,←add_smul,mul_comm Complex.I,Complex.re_add_im]

lemma gppwComplexCFC_square (f g:ℝ→ℝ) (hf:Continuous f) (hg:Continuous g) :
    star (cfc f gppwAdjacency+Complex.I•cfc g gppwAdjacency)*
      (cfc f gppwAdjacency+Complex.I•cfc g gppwAdjacency) =
    cfc (fun x=>f x^2+g x^2) gppwAdjacency := by
  have ha : IsSelfAdjoint gppwAdjacency := gppw_adjacency_star
  let U : GPPWOp := cfc f gppwAdjacency
  let V : GPPWOp := cfc g gppwAdjacency
  have hU : star U=U := (cfc_predicate (p:=IsSelfAdjoint) f gppwAdjacency : IsSelfAdjoint U)
  have hV : star V=V := (cfc_predicate (p:=IsSelfAdjoint) g gppwAdjacency : IsSelfAdjoint V)
  have hcomm : U*V=V*U := (cfc_commute_cfc f g gppwAdjacency).eq
  have hcalc : cfc (fun x=>f x^2+g x^2) gppwAdjacency = U*U+V*V := by
    rw [cfc_add (a:=gppwAdjacency) (fun x=>f x^2) (fun x=>g x^2)
      (hf.pow 2).continuousOn (hg.pow 2).continuousOn,
      cfc_pow f 2 _ hf.continuousOn ha,cfc_pow g 2 _ hg.continuousOn ha]
    simp [U,V,pow_two]
  rw [hcalc]
  change star (U+Complex.I•V)*(U+Complex.I•V)=_
  rw [star_add,star_smul,hU,hV,show star Complex.I= -Complex.I by simp]
  rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  have hI: (-Complex.I)*Complex.I=1 := by simp [Complex.I_mul_I]
  rw [hcomm,hI,one_smul,neg_smul]
  abel

lemma gppwSeriesLp (N:ℕ) (z:ℂ) {p:ℝ} (hp:0<p) :
    groupCoreLp p (gppwSeriesCoeffs N z) =
      ((∫ θ in (0:ℝ)..Real.pi, ‖gppwSeriesEval N z (2*gppwSqrt*Real.cos θ)‖^p *
        gppwWeight θ)/gppwWeightMass)^(1/p) := by
  let f : ℝ→ℝ := fun x=>(gppwSeriesRe N z).eval x
  let g : ℝ→ℝ := fun x=>(gppwSeriesIm N z).eval x
  have hf : Continuous f := Polynomial.continuous _
  have hg : Continuous g := Polynomial.continuous _
  have ha : IsSelfAdjoint gppwAdjacency := gppw_adjacency_star
  have hA : groupAlgebraOp (gppwSeriesCoeffs N z) =
      cfc f gppwAdjacency+Complex.I•cfc g gppwAdjacency := by
    rw [gppwSeriesOp,cfc_polynomial _ _ ha,cfc_polynomial _ _ ha]
  unfold groupCoreLp
  dsimp only
  rw [hA,gppwComplexCFC_square f g hf hg]
  have hc : Continuous (fun x:ℝ => (f x^2+g x^2)^(p/2)) :=
    (Real.continuous_rpow_const (by positivity)).comp ((hf.pow 2).add (hg.pow 2))
  rw [←cfc_comp' (fun x:ℝ=>Real.rpow x (p/2)) (fun x=>f x^2+g x^2) gppwAdjacency
    (Real.continuous_rpow_const (by positivity)).continuousOn ((hf.pow 2).add (hg.pow 2)).continuousOn ha]
  let F : C(gppwSpectrumInterval,ℝ) := ⟨fun x=>(f x^2+g x^2)^(p/2),hc.comp continuous_subtype_val⟩
  have hF : gppwCFC F = cfc (fun x:ℝ=>Real.rpow (f x^2+g x^2) (p/2)) gppwAdjacency := by
    rw [cfc_apply (fun x:ℝ => Real.rpow (f x^2+g x^2) (p/2)) gppwAdjacency ha (show ContinuousOn (fun x:ℝ => Real.rpow (f x^2+g x^2) (p/2)) _ from hc.continuousOn)]
    rfl
  rw [←hF,gppw_actual_kesten]
  change (((∫ θ in (0:ℝ)..Real.pi,F (gppwAngle θ)*gppwWeight θ)/gppwWeightMass)^(1/p)) = _
  congr 2
  apply intervalIntegral.integral_congr
  intro θ hθ
  apply congrArg (fun x:ℝ=>x*gppwWeight θ)
  change (f (2*gppwSqrt*Real.cos θ)^2+g (2*gppwSqrt*Real.cos θ)^2)^(p/2)=_
  rw [show f (2*gppwSqrt*Real.cos θ)=(gppwSeriesEval N z (2*gppwSqrt*Real.cos θ)).re from
    (gppwSeriesEval_re _ _ _).symm,
    show g (2*gppwSqrt*Real.cos θ)=(gppwSeriesEval N z (2*gppwSqrt*Real.cos θ)).im from
    (gppwSeriesEval_im _ _ _).symm]
  rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm,← Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

lemma gppwSeriesEval_angle (N:ℕ) (z:ℂ) (θ:ℝ):
    gppwSeriesEval N z (2*gppwSqrt*Real.cos θ) =
      ∑ n∈range N,z^n*(gppwP n (Real.cos θ):ℂ) := by
  unfold gppwSeriesEval
  apply Finset.sum_congr rfl
  intro n hn
  unfold gppwP
  push_cast
  ring

#print axioms gppwSeries_phase
#print axioms gppwSeriesLp
end
end R407
