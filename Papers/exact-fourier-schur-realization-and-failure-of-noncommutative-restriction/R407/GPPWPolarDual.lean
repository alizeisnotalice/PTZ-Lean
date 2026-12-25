import R407.GPPWPolar
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]

lemma gppwPolarFactor_real (t:ℝ) (ht:0<t) (r:ℝ):
    gppwPolarFactor t (r:ℂ)=((t^((r-1)/2):ℝ):ℂ):=by
  rw [gppwPolarFactor,if_neg ht.ne',Real.rpow_def_of_pos ht,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gppwPolarPower_trace (A:Matrix I I ℂ) {p:ℝ} (hp:1<p):
    Matrix.trace (star (gppwPolarPower A ((p-1:ℝ):ℂ))*A)=((finiteSchatten p A)^p:ℝ):=by
  let U:=gppwEigenU A
  let D:=Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) ((p-1:ℝ):ℂ))
  have hD:star D=D:=by
    unfold D
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext i
    have hh:=gppwPolarFactor_star (gppwEigen A i) ((p-1:ℝ):ℂ)
    simpa only [Complex.star_def,Complex.conj_ofReal] using hh
  have hAU:=gppwEigen_diag A
  change star (A*U)*(A*U)=Matrix.diagonal (fun i=>(gppwEigen A i:ℂ)) at hAU
  change Matrix.trace (star (A*U*D*star U)*A)=_
  rw [StarMul.star_mul,StarMul.star_mul,star_star,hD]
  have htrace:Matrix.trace (U*(D*star (A*U))*A)=
      Matrix.trace (D*(star (A*U)*(A*U))):=by
    rw [show U*(D*star (A*U))*A=U*(D*(star (A*U)*A)) by noncomm_ring,Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  rw [htrace,hAU,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,finiteSchatten_pow_trace A (by linarith:0<p)]
  have htraceC:=matrix_trace_cfc (star A*A) (Matrix.posSemidef_conjTranspose_mul_self A).1 (fun t:ℝ=>t^(p/2))
  change _=((Matrix.trace (cfc (fun t:ℝ=>t^(p/2)) (star A*A))).re:ℂ)
  rw [htraceC,Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  let t:=gppwEigen A i
  change gppwPolarFactor t ((p-1:ℝ):ℂ)*(t:ℂ)=((t^(p/2):ℝ):ℂ)
  by_cases h0:t=0
  · simp [h0,gppwPolarFactor,Real.zero_rpow (by linarith: p/2≠0)]
  · have ht:0<t:=lt_of_le_of_ne (gppwEigen_nonneg A i) (Ne.symm h0)
    rw [gppwPolarFactor_real t ht,←Complex.ofReal_mul]
    congr 1
    calc
      _=t^((p-1-1)/2)*t^(1:ℝ):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add ht];congr 1;ring

/-- For every actual finite Schatten input a genuine norming dual matrix.
The trace is real and equals the input norm; no abstract dual norm assumption. -/
theorem gppw_norming_matrix (A:Matrix I I ℂ) {p q:ℝ} (hpq:p.HolderConjugate q):
    ∃ B:Matrix I I ℂ,finiteSchatten q B≤1∧
      Complex.re (Matrix.trace (star B*A))=finiteSchatten p A:=by
  let a:=finiteSchatten p A
  have ha:0≤a:=finiteSchatten_nonneg p A
  by_cases hz:a=0
  · have hA:A=0:=(finiteSchatten_definite A hpq.pos).1 hz
    refine ⟨0,?_,?_⟩
    · rw [finiteSchatten_zero hpq.symm.pos];norm_num
    · simp [hA,finiteSchatten_zero hpq.pos]
  have ha':0<a:=lt_of_le_of_ne ha (Ne.symm hz)
  let C:Matrix I I ℂ:=((a:ℂ)⁻¹)•A
  have hC:finiteSchatten p C=1:=by
    unfold C
    rw [finiteSchatten_smul _ _ hpq.pos,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
    exact inv_mul_cancel₀ hz
  let B:=gppwPolarPower C ((p-1:ℝ):ℂ)
  have hr:0<p-1:=sub_pos.mpr hpq.lt
  have he:q*(p-1)=p:=by
    have hsum:=hpq.inv_add_inv_eq_one
    field_simp [ne_of_gt hpq.pos,ne_of_gt hpq.symm.pos] at hsum
    nlinarith
  have hB:(finiteSchatten q B)^q=1:=by
    unfold B
    rw [gppwPolarPower_norm _ _ hpq.symm.pos (by rwa [Complex.ofReal_re]),Complex.ofReal_re,he,hC,Real.one_rpow]
  have hb:finiteSchatten q B=1:=(Real.rpow_left_inj (finiteSchatten_nonneg _ _) zero_le_one hpq.symm.pos.ne').mp
    (by rw [hB,Real.one_rpow])
  have ht:=gppwPolarPower_trace C hpq.lt
  rw [hC,Real.one_rpow,Complex.ofReal_one] at ht
  have hAC:A=(a:ℂ)•C:=by unfold C;rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hz),one_smul]
  refine ⟨B,hb.le,?_⟩
  rw [show Matrix.trace (star B*A)=(a:ℂ)*Matrix.trace (star B*C) by rw [hAC,Matrix.mul_smul,Matrix.trace_smul];rfl,ht,mul_one,Complex.ofReal_re]

#print axioms gppw_norming_matrix
end
end R407
