import R368.ActualPaper
namespace R368
open scoped InnerProductSpace BigOperators ENNReal
noncomputable section
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The manuscript's *strict* perturbation bound, retaining the actual
2/3 squared-error gain rather than replacing it by 1. -/
theorem TailApprox.norm_diffOp_le_sharp {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (T : TailApprox B δ) (hδ : 0 ≤ δ) :
    ‖T.diffOp hδ‖ ≤ Real.sqrt (2*δ^2/3) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hsum_eq : ‖T.diffOp hδ x‖ ^ 2 =
      ∑' k : B.I, ‖⟪T.g k - B.basis k, x⟫_𝕜‖ ^ 2 := by
    change ‖(⟨fun k => ⟪T.g k - B.basis k, x⟫_𝕜, T.memlp_diff hδ x⟩ : lp (fun _ : B.I => 𝕜) 2)‖ ^ 2 = _
    simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (⟨fun k => ⟪T.g k - B.basis k, x⟫_𝕜, T.memlp_diff hδ x⟩ : lp (fun _ : B.I => 𝕜) 2)
  have hle : ∀ k : B.I, ‖⟪T.g k - B.basis k, x⟫_𝕜‖ ^ 2 ≤
      ‖T.g k - B.basis k‖ ^ 2 * ‖x‖ ^ 2 := by
    intro k
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (@norm_inner_le_norm 𝕜 H _ _ _ (T.g k - B.basis k) x) 2
  have hsum_le : ∑' k : B.I, ‖⟪T.g k - B.basis k, x⟫_𝕜‖ ^ 2 ≤
      (∑' k : B.I, ‖T.g k - B.basis k‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [←tsum_mul_right]
    exact Summable.tsum_le_tsum hle
      (by simpa [Real.rpow_two] using (T.memlp_diff hδ x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal))
      ((T.summable_err_sq hδ).mul_right _)
  have hsq:‖T.diffOp hδ x‖ ^ 2 ≤ (Real.sqrt (2*δ^2/3)*‖x‖)^2 := by
    rw [hsum_eq,mul_pow,Real.sq_sqrt (by positivity)]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right (T.tsum_err_sq_le hδ) (sq_nonneg _))
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem TailApprox.norm_errOp_lt {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (T : TailApprox B δ) (hδ : 0 < δ) :
    ‖T.errOp hδ.le‖ < δ := by
  have hs:Real.sqrt (2*δ^2/3)<δ:=by
    have h:=Real.sq_sqrt (show 0≤2*δ^2/3 by positivity)
    nlinarith [Real.sqrt_nonneg (2*δ^2/3),sq_pos_of_pos hδ]
  rw [T.errOp_eq hδ.le,norm_neg]
  calc _≤‖T.diffOp hδ.le‖*‖T.basisReprSymmCLM‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _≤Real.sqrt (2*δ^2/3)*1:=by
      gcongr
      · exact T.norm_diffOp_le_sharp hδ.le
      · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
          simpa [TailApprox.basisReprSymmCLM] using le_of_eq (B.basis.repr.symm.norm_map y)
    _<δ:=by simpa using hs

/-- All bounded coefficient sequences have an absolutely convergent
synthesis, with a true bounded linear map on the Mathlib ℓ∞ space. -/
lemma synthesis_summable_norm (u:ℕ→H) (hu:Summable (fun n=>‖u n‖))
    (a:lp (fun _:ℕ=>𝕜) ⊤):Summable (fun n=>‖a n • u n‖):=by
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a n) (norm_nonneg _))
    (hu.mul_left ‖a‖)

lemma synthesis_norm_bound (u:ℕ→H) (hu:Summable (fun n=>‖u n‖))
    (a:lp (fun _:ℕ=>𝕜) ⊤):
    ‖∑' n,a n • u n‖≤(∑' n,‖u n‖)*‖a‖:=by
  calc ‖∑' n,a n • u n‖≤∑' n,‖a n • u n‖:=norm_tsum_le_tsum_norm (synthesis_summable_norm u hu a)
    _≤∑' n,‖a‖*‖u n‖:=Summable.tsum_le_tsum (fun n=>by rw [norm_smul];exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a n) (norm_nonneg _))
      (synthesis_summable_norm u hu a) (hu.mul_left ‖a‖)
    _=_:=by rw [tsum_mul_left,mul_comm]

def synthesisOperator (u:ℕ→H) (hu:Summable (fun n=>‖u n‖)):lp (fun _:ℕ=>𝕜) ⊤ →L[𝕜] H:=
  LinearMap.mkContinuous
    {toFun:=fun a=>∑' n,a n • u n
     map_add':=fun a b=>by
       change (∑' n,((a+b) n) • u n)=_
       simp_rw [lp.coeFn_add,Pi.add_apply,add_smul]
       exact (synthesis_summable_norm u hu a).of_norm.tsum_add (synthesis_summable_norm u hu b).of_norm
     map_smul':=fun c a=>by
       change (∑' n,((c•a) n) • u n)=c • ∑' n,a n • u n
       simp_rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_smul]
       exact Summable.tsum_const_smul c (synthesis_summable_norm u hu a).of_norm}
    (∑' n,‖u n‖) (synthesis_norm_bound u hu)

theorem WeightedReconData.synthesis_norm {f:ℕ→H} {A:ℝ} {η:ℕ→ℝ}
    (D:WeightedReconData (𝕜:=𝕜) f A η):
    ‖synthesisOperator (𝕜:=𝕜) D.u D.summable_norm_u‖≤(Real.sqrt A)⁻¹:=
  (LinearMap.mkContinuous_norm_le _ (tsum_nonneg (fun _=>norm_nonneg _)) _).trans D.tsum_norm_u_le

end
end R368
