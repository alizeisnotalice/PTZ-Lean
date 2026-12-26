import R427.HardyOperatorGates
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local notation "conj" => starRingEnd ℂ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma receiver_row_kernel {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (T : E→L[ℂ] L2Seq ℂ) (hT : ∀ n,T (rowCoeffVector F n)=weightedBasis (radialWeights F) n)
    (i j : unitDisk) :
    let F0 := fun z=>(F z).comp T.adjoint
    inner ℂ ((F0 i.1).adjoint 1) ((F0 j.1).adjoint 1)=∑' n,(radialWeights F n:ℂ)*diskCross i j^n := by
  dsimp only
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    receiver_coeff_eval hF T hT i.prop n,receiver_coeff_eval hF T hT j.prop n,RCLike.inner_apply,
    map_mul,map_pow,starRingEnd_self_apply,Complex.conj_ofReal]
  unfold diskCross
  rw [mul_pow]
  have hs : (Real.sqrt (radialWeights F n):ℂ)*(Real.sqrt (radialWeights F n):ℂ)=(radialWeights F n:ℂ) := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (show 0≤radialWeights F n from sq_nonneg _)]
  linear_combination (i.1^n*(conj j.1)^n)*hs

lemma kernel_profile_diag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (F0 : ℂ→(V→L[ℂ] ℂ)) (w : ℕ→ℝ) (hprof : ∀ i j : unitDisk,
      inner ℂ ((F0 i.1).adjoint 1) ((F0 j.1).adjoint 1)=∑' n,(w n:ℂ)*diskCross i j^n)
    {z : ℂ} (hz : z∈unitDisk) : ‖F0 z‖^2=radialProfile w ‖z‖ := by
  have H := hprof ⟨z,hz⟩ ⟨z,hz⟩
  rw [inner_self_eq_norm_sq_to_K,← rowRieszMap_apply,rowRiesz_norm] at H
  have H' : ∑' n,(w n:ℂ)*diskCross ⟨z,hz⟩ ⟨z,hz⟩^n=(radialProfile w ‖z‖:ℂ) := by
    unfold radialProfile
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    unfold diskCross
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_pow,pow_mul]
  rw [H'] at H
  apply Complex.ofReal_injective
  push_cast
  exact H

/-- Two-sided coefficient Riesz condition derives BOTH actual manuscript
gates: the Hardy operator lower form and pointwise radial profile upper.
In particular there is no assumption of the first gate in this result. -/
theorem paper_riesz_actual_gates {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hbound : ∀ z∈unitDisk,‖F z‖≤1) {c K : ℝ} (hc : 0<c) (hK : 0<K)
    (hR : ActualCoeffRiesz F c K) :
    (∀ z∈unitDisk,‖F z‖^2≤K*radialProfile (radialWeights F) ‖z‖) ∧
    ∀ u : L2Seq ℂ,c*(∑' n,cumulativeMass (radialWeights F) n*‖u n‖^2)≤
      ‖(actualHardyRowMultiplier F hF 1 (by norm_num) hbound).adjoint u‖^2 := by
  let w := radialWeights F
  let s := cumulativeMass w
  obtain ⟨hws,htotal⟩ := general_row_weight_sum hF hbound
  refine ⟨fun z hz=>rowRiesz_upper_profile hF hK.le hR hws hz,?_⟩
  obtain ⟨T,hT,hTb⟩ := row_weighted_receiver hc hR
  let F0 := fun z=>(F z).comp T.adjoint
  have hF0 : DifferentiableOn ℂ F0 unitDisk := hF.clm_comp (differentiableOn_const _)
  have hprof := receiver_row_kernel hF T hTb
  have hdiag : ∀ z∈unitDisk,‖F0 z‖^2=radialProfile w ‖z‖ :=
    fun z hz=>kernel_profile_diag F0 w hprof hz
  have hF0bound : ∀ z∈unitDisk,‖F0 z‖≤1 := by
    intro z hz
    have H := hdiag z hz
    have hP : radialProfile w ‖z‖≤1 := by
      unfold radialProfile
      refine (Summable.tsum_le_tsum (fun n=>mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (le_of_lt ((mem_unitDisk_iff _).mp hz)))) ?_ hws).trans htotal
      exact hws.of_nonneg_of_le (fun _=>by positivity)
        (fun n=>mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (le_of_lt ((mem_unitDisk_iff _).mp hz))))
    nlinarith [norm_nonneg (F0 z)]
  let M := actualHardyRowMultiplier F hF 1 (by norm_num) hbound
  let M0 := actualHardyRowMultiplier F0 hF0 1 (by norm_num) hF0bound
  let B := (Real.sqrt c)⁻¹
  have hB : 0≤B := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hTbnd : ∀ z∈unitDisk,‖(fun _ : ℂ=>T.adjoint) z‖≤B := by
    intro z hz; rw [ContinuousLinearMap.adjoint.norm_map]; exact hT
  let V := actualHardyOperatorMultiplier (fun _ : ℂ=>T.adjoint) (differentiableOn_const _) B hB hTbnd
  have hV : ‖V‖≤B := actualHardyOperatorMultiplier_norm _ _ _ _ _
  have hMe := actualHardyRowMultiplier_eval F hF 1 (by norm_num) hbound
  have hM0e := actualHardyRowMultiplier_eval F0 hF0 1 (by norm_num) hF0bound
  have hVe := actualHardyOperatorMultiplier_eval (fun _ : ℂ=>T.adjoint) (differentiableOn_const _) B hB hTbnd
  have hMV : M0=M.comp V := by
    ext u : 1
    apply hardyEval_injective
    intro z hz
    rw [ContinuousLinearMap.comp_apply,hM0e u ⟨z,hz⟩,hMe (V u) ⟨z,hz⟩,hVe u ⟨z,hz⟩]
    rfl
  have hs0 := cumulativeMass_nonneg w (fun _=>sq_nonneg _)
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun n _=>sq_nonneg _)).trans htotal
  let D := hardyDiagRoot s hs0 hs1
  have hM0D : M0.adjoint.adjoint.comp M0.adjoint=D.adjoint.comp D := by
    apply hardy_square_eq_of_kernel_pairs
    intro i j
    rw [rowHardy_pair hM0e,actualToeplitzKernel,receiver_row_kernel hF T hTb,hardyDiagRoot_kernel_pair]
    change (∑' n,(w n:ℂ)*diskCross i j^n)*(1-diskCross i j)⁻¹=∑' n,(s n:ℂ)*diskCross i j^n
    rw [← cumulative_mass_geom w (fun _=>sq_nonneg _) hs1 _ (diskCross_norm_lt i j)]
    have hNZ : 1-diskCross i j≠0 := sub_ne_zero.mpr (by
      intro hh; have H := diskCross_norm_lt i j; rw [← hh,norm_one] at H; linarith)
    field_simp
    ring
  intro u
  have hEnergy := comp_square_norm M0.adjoint D hM0D u
  rw [hardyDiagRoot_energy] at hEnergy
  rw [hMV,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply] at hEnergy
  have hVAdj : ‖V.adjoint‖≤B := by simpa using hV
  have H := pow_le_pow_left₀ (norm_nonneg _) (V.adjoint.le_of_opNorm_le hVAdj (M.adjoint u)) 2
  rw [hEnergy,mul_pow] at H
  have H' := mul_le_mul_of_nonneg_left H hc.le
  have he : c*B^2=1 := by
    unfold B
    rw [inv_pow,Real.sq_sqrt hc.le,mul_inv_cancel₀ (ne_of_gt hc)]
  rw [← mul_assoc,he,one_mul] at H'
  exact H'

end
end R427
