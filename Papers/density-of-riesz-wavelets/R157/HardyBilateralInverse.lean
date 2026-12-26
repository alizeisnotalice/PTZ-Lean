import R157.HardyBilateralLift
namespace R157
open Set Filter Metric Function
open scoped Topology lp ENNReal
noncomputable section
set_option maxHeartbeats 1200000
variable {E F:Type*}
variable [NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]
lemma actualBilateralLift_tendsto (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0 ≤ C)(hNorm:‖T‖ ≤ C)(a:ℓ²(ℤ,E)):
    Tendsto (fun N=>bilateralApprox T N a) atTop (𝓝 (actualBilateralLift P T hT hC hNorm a)):=
  bilateralLiftValue_tendsto P T hT hC hNorm a
lemma actualBilateralLift_bound (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0 ≤ C)(hNorm:‖T‖ ≤ C):
    ‖actualBilateralLift P T hT hC hNorm‖ ≤ C:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro a
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
      (actualBilateralLift_tendsto P T hT hC hNorm a))
    (Eventually.of_forall (fun N=>bilateralApprox_bound T hC hNorm N a))

lemma bilateralApprox_right (T:HardySeq E→L[ℂ]HardySeq F)(Q:HardySeq F→L[ℂ]HardySeq E)
    (h:T.comp Q=1)(N:ℕ)(a:ℓ²(ℤ,F)):
    bilateralApprox T N (bilateralApprox Q N a)=bilateralProjection N a:=by
  let e:=bilateralEmbedding N
  change lpInsert e (T (lpRestrict e (lpInsert e (Q (lpRestrict e a)))))=lpInsert e (lpRestrict e a)
  rw [lpRestrict_insert]
  have H:=DFunLike.congr_fun h (lpRestrict e a)
  change T (Q (lpRestrict e a))=lpRestrict e a at H
  rw [H]

/-- Strong bilateral limits preserve the right-inverse identity, by
uniform operator bounds and the genuine monotone left cutoffs. -/
theorem actual_bilateral_right_inverse (P:ℕ→E→L[ℂ]F)(R:ℕ→F→L[ℂ]E)
    (T:HardySeq E→L[ℂ]HardySeq F)(Q:HardySeq F→L[ℂ]HardySeq E)
    (hT:ToeplitzColumns P T)(hQ:ToeplitzColumns R Q){C D:ℝ}(hC:0 ≤ C)(hD:0 ≤ D)
    (hNT:‖T‖ ≤ C)(hNQ:‖Q‖ ≤ D)(h:T.comp Q=1):
    (actualBilateralLift P T hT hC hNT).comp (actualBilateralLift R Q hQ hD hNQ)=1:=by
  apply ContinuousLinearMap.ext
  intro a
  let b:=actualBilateralLift R Q hQ hD hNQ a
  let c:=actualBilateralLift P T hT hC hNT b
  change c=a
  have hB:Tendsto (fun N=>bilateralApprox Q N a) atTop (𝓝 b):=
    actualBilateralLift_tendsto R Q hQ hD hNQ a
  have hC':Tendsto (fun N=>bilateralApprox T N b) atTop (𝓝 c):=
    actualBilateralLift_tendsto P T hT hC hNT b
  have hDiff:Tendsto (fun N=>bilateralApprox T N (bilateralApprox Q N a-b)) atTop (𝓝 (0:ℓ²(ℤ,F))):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun N=>norm_nonneg _) (fun N=>bilateralApprox_bound T hC hNT N _)
    have hMinus:Tendsto (fun N=>bilateralApprox Q N a-b) atTop (𝓝 (b-b)):=
      hB.sub (tendsto_const_nhds : Tendsto (fun _:ℕ=>b) atTop (𝓝 b))
    have hN:=continuous_norm.continuousAt.tendsto.comp hMinus
    simpa only [Function.comp_def,sub_self,norm_zero,mul_zero] using hN.const_mul C
  have H:=hC'.add hDiff
  simp only [add_zero,map_sub,add_sub_cancel] at H
  have H':Tendsto (fun N=>bilateralApprox T N (bilateralApprox Q N a)) atTop (𝓝 c):=by
    refine H.congr' (Eventually.of_forall (fun N=>?_))
    abel
  simp_rw [bilateralApprox_right T Q h] at H'
  exact tendsto_nhds_unique H' (bilateralProjection_tendsto a)
end
end R157
