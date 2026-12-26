import R157.CoronaActualScalarSolve
namespace R157
open Real
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 600000
local instance coronaPolyPeriodPos:Fact (0<2*Real.pi):=⟨by positivity⟩

def coronaPolynomialSeq (c:ℕ→ℂ)(N:ℕ):CoronaHardySeq:=
  ∑j∈Finset.range N,lp.single 2 j (c j)
lemma coronaPolynomialSeq_apply (c:ℕ→ℂ)(N j:ℕ):
    coronaPolynomialSeq c N j=if j<N then c j else 0:=by
  classical
  unfold coronaPolynomialSeq
  rw [lp.coeFn_sum,Finset.sum_apply]
  by_cases h:j<N
  · rw [if_pos h,Finset.sum_eq_single j]
    · exact lp.single_apply_self (E:=fun _:ℕ=>ℂ) 2 j (c j)
    · intro k hk hkj;exact lp.single_apply_ne 2 k _ hkj.symm
    · intro hn;exact (hn (Finset.mem_range.mpr h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    exact lp.single_apply_ne 2 k _ (by have :=Finset.mem_range.mp hk;omega)

lemma coronaPolynomialSeq_sq_norm (c:ℕ→ℂ)(N:ℕ):
    ‖coronaPolynomialSeq c N‖^2=∑j∈Finset.range N,‖c j‖^2:=by
  rw [lp_square_norm,tsum_eq_sum (s:=Finset.range N)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [coronaPolynomialSeq_apply,if_pos (Finset.mem_range.mp hj)]
  · intro j hj
    have hn:¬j<N:=fun h=>hj (Finset.mem_range.mpr h)
    rw [coronaPolynomialSeq_apply,if_neg hn,norm_zero,zero_pow (by norm_num)]

/-- Actual finite positive Hardy boundary polynomial with true
normalized Haar measure and the precise sign. -/
theorem coronaPolynomialBoundary_ae (c:ℕ→ℂ)(N:ℕ):
    (coronaPositiveBoundary (coronaPolynomialSeq c N):CoronaCircle→ℂ)=ᵐ[coronaHaar]
      (hardyPolynomial c N)∘coronaCirclePoint:=by
  classical
  have hE:coronaPositiveBoundary (coronaPolynomialSeq c N)=
      ∑j∈Finset.range N,c j•coronaFourierBasis (j:ℤ):=by
    unfold coronaPositiveBoundary coronaPolynomialSeq
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [lpInsert_single]
    have H:coronaFourierBasis.repr.symm (lp.single 2 (coronaPositiveIndex j) (c j))=
        c j•coronaFourierBasis (j:ℤ):=by
      have hSingle:(lp.single 2 (j:ℤ) (c j):ℓ²(ℤ,ℂ))=c j•lp.single 2 (j:ℤ) (1:ℂ):=by
        rw [←lp.single_smul,smul_eq_mul,mul_one]
      rw [coronaPositiveIndex_apply,hSingle,map_smul,coronaFourierBasis.repr_symm_single]
    exact H
  rw [hE]
  have hAll:∀ᵐt∂coronaHaar,∀j:ℕ,(coronaFourierBasis (j:ℤ):CoronaCircle→ℂ) t=
      (coronaCirclePoint t)^j:=by
    apply ae_all_iff.2
    intro j
    have H:=coeFn_fourierLp (T:=2*Real.pi) 2 (j:ℤ)
    filter_upwards [H] with t ht
    change (coronaFourierBasis (j:ℤ):CoronaCircle→ℂ) t=(coronaCirclePoint t)^j
    have hEq:coronaFourierBasis (j:ℤ)=fourierLp 2 (j:ℤ):=
      congrFun (coe_fourierBasis (T:=2*Real.pi)) (j:ℤ)
    rw [hEq,ht,coronaFourier_nat_power]
  have hSc:∀ᵐt∂coronaHaar,∀j:ℕ,(c j•coronaFourierBasis (j:ℤ):CoronaL2) t=
      c j*(coronaFourierBasis (j:ℤ):CoronaCircle→ℂ) t:=by
    apply ae_all_iff.2
    intro j
    filter_upwards [Lp.coeFn_smul (c j) (coronaFourierBasis (j:ℤ))] with t ht
    exact ht
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun j=>c j•coronaFourierBasis (j:ℤ)),hAll,hSc]
      with t ht hall hsc
  rw [ht,Finset.sum_apply]
  change (∑j∈Finset.range N,(c j•coronaFourierBasis (j:ℤ):CoronaL2) t)=
    ∑j∈Finset.range N,c j*(coronaCirclePoint t)^j
  exact Finset.sum_congr rfl (fun j hj=>by rw [hsc j,hall j])

/-- Uniform actual polynomial H² preimage theorem for one analytic
row, with no restriction on degree or input size. It follows from
normalized exact disk correction and positive boundary Parseval. -/
theorem actual_scalar_Hardy_polynomial_solve {R:ℝ}(hR:1<R){n:ℕ}
    (f:Fin n→ℂ→ℂ)(hf:∀i,AnalyticOnNhd ℂ (f i) (ball 0 R))
    (hD:∀z∈ball (0:ℂ) R,coronaDenominator f z≠0)
    (M K:ℝ)(hM:0≤M)(hK:0≤K)
    (hF:∀i z,z∈closedBall (0:ℂ) 1→‖f i z‖≤M)
    (hInv:∀z∈closedBall (0:ℂ) 1,‖(coronaDenominator f z)⁻¹‖≤K)
    (a:Fin n→ℕ→ℂ)(ha:∀i,Summable (fun j=>‖a i j‖))
    (hEq:∀i,EqOn (f i) (fun z=>∑'j,a i j*z^j) (closedBall 0 1))
    (y:CoronaHardySeq)(N:ℕ):
    ∃b:Fin n→CoronaHardySeq,
      (∀k:ℕ,∑i:Fin n,∑j∈Finset.range (k+1),a i j*b i (k-j)=coronaPolynomialSeq y N k)∧
      ∀i,‖b i‖≤(M*K+(n:ℝ)*M*coronaCorrectionC n M K)*‖coronaPolynomialSeq y N‖:=by
  let p:=coronaPolynomialSeq y N
  let D:=M*K+(n:ℝ)*M*coronaCorrectionC n M K
  have hD0:0≤D:=by
    have hC:=coronaCorrectionC_nonneg n hM hK
    unfold D;positivity
  by_cases hp:p=0
  · refine ⟨fun _=>0,?_ ,?_⟩
    · intro k;change _=p k;rw [hp];simp
    · intro i;change ‖(0:CoronaHardySeq)‖≤D*‖p‖;rw [hp];simp
  let T:=‖p‖
  have hT:0<T:=norm_pos_iff.mpr hp
  let c:=fun j:ℕ=>(T:ℂ)⁻¹*y j
  let h:=hardyPolynomial c N
  let q:=coronaPolynomialSeq c N
  let H:=coronaPositiveBoundary q
  have hq:q=(T:ℂ)⁻¹•p:=by
    apply lp.ext;funext j
    change coronaPolynomialSeq c N j=(T:ℂ)⁻¹*coronaPolynomialSeq y N j
    rw [coronaPolynomialSeq_apply,coronaPolynomialSeq_apply]
    split_ifs <;> simp [c]
  have hqNorm:‖q‖=1:=by
    rw [hq,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hT.le]
    change T⁻¹*T=1
    exact inv_mul_cancel₀ hT.ne'
  have hAnalytic:AnalyticOnNhd ℂ h (ball 0 R):=
    Finset.analyticOnNhd_fun_sum _ (fun j _=>analyticOnNhd_const.mul (analyticOnNhd_id.pow j))
  have hHnorm:‖H‖≤1:=le_of_eq ((coronaPositiveBoundary_norm q).trans hqNorm)
  have hHE:circleAverage (fun z=>‖h z‖^2) 0 1≤1:=by
    change circleAverage (fun z=>‖∑j∈Finset.range N,c j*z^j‖^2) 0 1≤1
    rw [corona_finite_polynomial_energy,←coronaPolynomialSeq_sq_norm]
    change ‖q‖^2≤1
    rw [hqNorm];norm_num
  obtain ⟨b,hb,hbn⟩:=actual_scalar_Hardy_normalized_solve hR f h H hf hAnalytic hD
    M K hM hK hF hInv a ha hEq (coronaPolynomialBoundary_ae c N) hHnorm hHE
  refine ⟨fun i=>(T:ℂ)•b i,?_ ,?_⟩
  · intro k
    have hh:=hb k
    change _=fourierCoeff (coronaPositiveBoundary q) (k:ℤ) at hh
    rw [coronaPositiveBoundary_coefficient,hq] at hh
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at hh ⊢
    have hScale:(∑i:Fin n,∑j∈Finset.range (k+1),a i j*((T:ℂ)*b i (k-j)))=
        (T:ℂ)*(∑i:Fin n,∑j∈Finset.range (k+1),a i j*b i (k-j)):=by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hScale,hh,←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne'),one_mul]
  · intro i
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hT.le]
    exact (mul_le_mul_of_nonneg_left (hbn i) hT.le).trans_eq (by ring)
end
end R157
