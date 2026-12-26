import R427.CompleteProfile
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local notation "conj" => starRingEnd ℂ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma rowHardy_pair {F : ℂ→(E→L[ℂ] ℂ)} {M : L2Seq E→L[ℂ] L2Seq ℂ}
    (hM : IsHardyRowMultiplier F M) (i j : unitDisk) :
    inner ℂ (M.adjoint (hardyKernel i (1:ℂ))) (M.adjoint (hardyKernel j (1:ℂ)))=
      actualToeplitzKernel F i j := by
  rw [hardyRow_adjoint_kernel hM,hardyRow_adjoint_kernel hM,hardyKernel_pair]
  rfl

lemma actualRadial_toeplitz_kernel {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (hbound : ∀ z∈unitDisk,‖F z‖≤1) (i j : unitDisk) :
    actualToeplitzKernel F i j=referenceToeplitzKernel (cumulativeMass (radialWeights F)) i j := by
  let w := radialWeights F
  let s := cumulativeMass w
  obtain ⟨hws,htotal⟩ := radial_weight_sum hF hrad hbound
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun n _=>sq_nonneg _)).trans htotal
  have hj : conj j.1∈unitDisk := (mem_unitDisk_iff _).2
    (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp j.prop)
  have H := (actual_radial_kernel_hasSum hF hrad i.prop hj).tsum_eq
  have he : inner ℂ ((F i.1).adjoint (1:ℂ)) ((F j.1).adjoint (1:ℂ))=∑' n,(w n:ℂ)*diskCross i j^n := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simpa [actualRowKernel,analyticReverseRiesz,diskCross,RCLike.inner_apply] using H.symm
  unfold actualToeplitzKernel referenceToeplitzKernel
  rw [he,← cumulative_mass_geom w (fun _=>sq_nonneg _) hs1 _ (diskCross_norm_lt i j)]
  have hNZ : 1-diskCross i j≠0 := sub_ne_zero.mpr (by
    intro hh; have H := diskCross_norm_lt i j; rw [← hh,norm_one] at H; linarith)
  field_simp
  ring

lemma hardyEval_inner (z : unitDisk) (u v : L2Seq ℂ)
    (h : inner ℂ (hardyKernel z (1:ℂ)) u=inner ℂ (hardyKernel z (1:ℂ)) v) :
    hardyEval u z.1=hardyEval v z.1 := by
  simpa [hardyKernel_eval,RCLike.inner_apply] using h

/-- Two bounded self-adjoint squared operators agreeing on Hardy kernel
pairs agree on all H² vectors. The proof uses actual Taylor evaluation
injectivity, not an assumed density/extension. -/
lemma hardy_square_eq_of_kernel_pairs {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (T : L2Seq ℂ→L[ℂ] V) (S : L2Seq ℂ→L[ℂ] W)
    (h : ∀ i j : unitDisk,inner ℂ (T (hardyKernel i (1:ℂ))) (T (hardyKernel j (1:ℂ)))=
      inner ℂ (S (hardyKernel i (1:ℂ))) (S (hardyKernel j (1:ℂ)))) :
    T.adjoint.comp T=S.adjoint.comp S := by
  have hk (j : unitDisk) : T.adjoint (T (hardyKernel j (1:ℂ)))=S.adjoint (S (hardyKernel j (1:ℂ))) := by
    apply hardyEval_injective
    intro z hz
    apply hardyEval_inner ⟨z,hz⟩
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    exact h _ _
  ext u : 1
  apply hardyEval_injective
  intro z hz
  apply hardyEval_inner ⟨z,hz⟩
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,hk]

/-- Actual radial M_F M_F* is precisely the positive diagonal cumulative
mass operator on H². -/
theorem actual_radial_Hardy_diagonal {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (hbound : ∀ z∈unitDisk,‖F z‖≤1) :
    let M := actualHardyRowMultiplier F hF 1 (by norm_num) hbound
    let w := radialWeights F
    let s := cumulativeMass w
    ∃ h0 : ∀ n,0≤s n,∃ h1 : ∀ n,s n≤1,
      M.comp M.adjoint=(hardyDiagRoot s h0 h1).adjoint.comp (hardyDiagRoot s h0 h1) := by
  dsimp only
  let M := actualHardyRowMultiplier F hF 1 (by norm_num) hbound
  let w := radialWeights F
  let s := cumulativeMass w
  obtain ⟨hws,htotal⟩ := radial_weight_sum hF hrad hbound
  have hs0 := cumulativeMass_nonneg w (fun _=>sq_nonneg _)
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun n _=>sq_nonneg _)).trans htotal
  refine ⟨hs0,hs1,?_⟩
  have H := hardy_square_eq_of_kernel_pairs M.adjoint (hardyDiagRoot s hs0 hs1) ?_
  · simpa using H
  · intro i j
    rw [rowHardy_pair (actualHardyRowMultiplier_eval F hF 1 (by norm_num) hbound),
      actualRadial_toeplitz_kernel hF hrad hbound,hardyDiagRoot_kernel_pair]
    rfl

end
end R427
