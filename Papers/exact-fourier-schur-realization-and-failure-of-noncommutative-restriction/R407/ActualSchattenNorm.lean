import R407.ActualSchattenTriangle
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]

lemma finiteSchatten_pow_trace (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    (finiteSchatten p A)^p=Complex.re (Matrix.trace (cfc (fun t:ℝ=>t^(p/2)) (star A*A))) := by
  rw [matrix_trace_cfc (star A*A) (Matrix.posSemidef_conjTranspose_mul_self A).1]
  simp only [Complex.re_sum,Complex.ofReal_re]
  let w:ℝ:=∑i:I,Real.rpow ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i) (p/2)
  have hw:0≤w:=Finset.sum_nonneg (fun i _=>Real.rpow_nonneg ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _)
  change (w^(1/p))^p=w
  rw [←Real.rpow_mul hw,show (1/p)*p=1 by field_simp,Real.rpow_one]

lemma finiteSchatten_eq_of_pow_eq {p:ℝ}(hp:0<p)(A B:Matrix I I ℂ)
    (h:(finiteSchatten p A)^p=(finiteSchatten p B)^p) :
    finiteSchatten p A=finiteSchatten p B := by
  apply (Real.rpow_left_inj (finiteSchatten_nonneg p A) (finiteSchatten_nonneg p B) hp.ne').mp h

theorem finiteSchatten_definite (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    finiteSchatten p A=0 ↔ A=0 := by
  constructor
  · intro h
    let B:=star A*A
    let hB:Matrix.IsHermitian B:=(Matrix.posSemidef_conjTranspose_mul_self A).1
    let w:ℝ:=∑i:I,Real.rpow (hB.eigenvalues i) (p/2)
    have hw:∀i:I,0≤Real.rpow (hB.eigenvalues i) (p/2):=fun i=>Real.rpow_nonneg
      ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _
    have hsum:0≤w:=Finset.sum_nonneg (fun i _=>hw i)
    change w^(1/p)=0 at h
    have hz:w=0:=(Real.rpow_eq_zero hsum (by positivity:1/p≠0)).mp h
    have hzero:∀i:I,hB.eigenvalues i=0:=by
      intro i
      have hterm:Real.rpow (hB.eigenvalues i) (p/2)=0:=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hw j)).mp hz i (Finset.mem_univ i)
      exact (Real.rpow_eq_zero ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) (by positivity)).mp hterm
    have hBz:B=0 := by
      rw [hB.spectral_theorem]
      simp_rw [Function.comp_def,hzero,RCLike.ofReal_zero,Matrix.diagonal_zero,mul_zero,zero_mul]
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hBz
  · rintro rfl
    exact finiteSchatten_zero hp

theorem finiteSchatten_star_eq (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    finiteSchatten p (star A)=finiteSchatten p A := by
  apply finiteSchatten_eq_of_pow_eq hp
  rw [finiteSchatten_pow_trace (star A) hp,finiteSchatten_pow_trace A hp,star_star,
    ←matrix_trace_cfc_squares A (fun t:ℝ=>t^(p/2)) (Real.zero_rpow (by positivity))]

theorem finiteSchatten_unitary_left (A U:Matrix I I ℂ) (hU:star U*U=1) {p:ℝ}(hp:0<p):
    finiteSchatten p (U*A)=finiteSchatten p A := by
  apply finiteSchatten_eq_of_pow_eq hp
  rw [finiteSchatten_pow_trace (U*A) hp,finiteSchatten_pow_trace A hp,
    StarMul.star_mul,mul_assoc (star A),←mul_assoc (star U),hU,one_mul]

theorem finiteSchatten_unitary_right (A U:Matrix I I ℂ) (hU:U*star U=1) {p:ℝ}(hp:0<p):
    finiteSchatten p (A*U)=finiteSchatten p A := by
  rw [←finiteSchatten_star_eq (A*U) hp,StarMul.star_mul,
    finiteSchatten_unitary_left (star A) (star U) (by rw [star_star,hU]) hp,
    finiteSchatten_star_eq A hp]

theorem finiteSchatten_smul (c:ℂ) (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    finiteSchatten p (c•A)=‖c‖*finiteSchatten p A := by
  let B:=star A*A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hB:IsSelfAdjoint B:=IsSelfAdjoint.star_mul_self A
  have hBps:Matrix.PosSemidef B:=Matrix.posSemidef_conjTranspose_mul_self A
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hScale:star (c•A)*(c•A)=((‖c‖^2:ℝ):ℂ) • B := by
    rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    have he:star c*c=((‖c‖^2:ℝ):ℂ):=by
      rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    rw [he]
  have hCfc:cfc f (((‖c‖^2:ℝ):ℂ) • B)=((‖c‖^p:ℝ):ℂ) • cfc f B := by
    have hS:cfc (fun t:ℝ=>‖c‖^2*t) B= (‖c‖^2:ℝ) • B:=cfc_const_mul_id _ B hB
    change cfc (fun t:ℝ=>‖c‖^2*t) B=((‖c‖^2:ℝ):ℂ) • B at hS
    rw [←hS,←cfc_comp' f (fun t:ℝ=>‖c‖^2*t) B hf.continuousOn (by fun_prop) hB]
    have hfun:cfc (fun t:ℝ=>f (‖c‖^2*t)) B=cfc (fun t=>‖c‖^p*f t) B:=by
      apply cfc_congr
      intro t ht
      have ht0:0≤t:=by
        rw [hBps.1.eigenvalues_eq_spectrum_real] at ht
        obtain ⟨i,rfl⟩:=ht
        exact hBps.eigenvalues_nonneg i
      change (‖c‖^2*t)^(p/2)=‖c‖^p*t^(p/2)
      rw [Real.mul_rpow (sq_nonneg _) ht0,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg c)]
      congr 1
      norm_num <;> ring
    rw [hfun,cfc_const_mul _ _ _ hf.continuousOn]
    rfl
  have hpw:(finiteSchatten p (c•A))^p=(‖c‖*finiteSchatten p A)^p := by
    rw [finiteSchatten_pow_trace (c•A) hp,hScale,hCfc,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
      Real.mul_rpow (norm_nonneg _) (finiteSchatten_nonneg p _),←finiteSchatten_pow_trace A hp]
  exact (Real.rpow_left_inj (finiteSchatten_nonneg p _) (mul_nonneg (norm_nonneg _) (finiteSchatten_nonneg p _))
    hp.ne').mp hpw

end
end R407
