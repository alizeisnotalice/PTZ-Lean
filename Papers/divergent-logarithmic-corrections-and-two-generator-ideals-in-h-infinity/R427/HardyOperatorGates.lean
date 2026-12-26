import R427.HardyOperatorMultiplier
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local notation "conj" => starRingEnd ℂ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma comp_square_norm {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (T : L2Seq ℂ→L[ℂ] V) (S : L2Seq ℂ→L[ℂ] W)
    (he : T.adjoint.comp T=S.adjoint.comp S) (u : L2Seq ℂ) : ‖T u‖^2=‖S u‖^2 := by
  have H := congrArg (fun A : L2Seq ℂ→L[ℂ] L2Seq ℂ=>inner ℂ (A u) u) he
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left] at H
  simp only [inner_self_eq_norm_sq_to_K] at H
  exact_mod_cast H

lemma rowHardy_radial_norm_sq {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (hbound : ∀ z∈unitDisk,‖F z‖≤1) (u : L2Seq ℂ) :
    ‖(actualHardyRowMultiplier F hF 1 (by norm_num) hbound).adjoint u‖^2=
      ∑' n,cumulativeMass (radialWeights F) n*‖u n‖^2 := by
  obtain ⟨h0,h1,he⟩ := actual_radial_Hardy_diagonal hF hrad hbound
  let M := actualHardyRowMultiplier F hF 1 (by norm_num) hbound
  let S := hardyDiagRoot (cumulativeMass (radialWeights F)) h0 h1
  have H : M.adjoint.adjoint.comp M.adjoint=S.adjoint.comp S := by simpa [M,S] using he
  exact (comp_square_norm M.adjoint S H u).trans (hardyDiagRoot_energy _ _ _ _)

lemma columnOp_norm_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (v : W) :
    ‖columnOp v‖≤‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  rw [columnOp_apply,norm_smul,mul_comm]
lemma columnOp_diffOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {v : ℂ→W} (hv : DifferentiableOn ℂ v unitDisk) :
    DifferentiableOn ℂ (fun z=>columnOp (v z)) unitDisk :=
  (ContinuousLinearMap.smulRightL ℂ ℂ W (ContinuousLinearMap.id ℂ ℂ)).differentiable.comp_differentiableOn hv

/-- Exact radial Toeplitz domination as a true H² operator quadratic form,
with 289 in place of the paper's 400. -/
theorem paper_radial_Toeplitz_domination {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (hbound : ∀ z∈unitDisk,‖F z‖≤1)
    {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤‖F z‖^2) :
    let T := fun z=>columnOp (τ z)
    ∃ hT : ∀ z∈unitDisk,‖T z‖≤1,∀ u : L2Seq ℂ,
      ‖(actualHardyRowMultiplier T (columnOp_diffOn hτ) 1 (by norm_num) hT).adjoint u‖^2≤
        289*(∑' n,cumulativeMass (radialWeights F) n*‖u n‖^2) := by
  dsimp only
  let T := fun z=>columnOp (τ z)
  have hT : ∀ z∈unitDisk,‖T z‖≤1 := fun z hz=>(columnOp_norm_le _).trans
    ((hgate z hz).trans (pow_le_one₀ (norm_nonneg _) (hbound z hz)))
  refine ⟨hT,?_⟩
  obtain ⟨G,hG,hGb,hEq⟩ := paper_radial_row_theorem hF hrad hbound hτ hgate
  let Gop := fun z=>columnOp (G z)
  have hGop : ∀ z∈unitDisk,‖Gop z‖≤17 := fun z hz=>(columnOp_norm_le _).trans (hGb z hz)
  let MF := actualHardyRowMultiplier F hF 1 (by norm_num) hbound
  let MG := actualHardyOperatorMultiplier Gop (columnOp_diffOn hG) 17 (by norm_num) hGop
  let MT := actualHardyRowMultiplier T (columnOp_diffOn hτ) 1 (by norm_num) hT
  have hMGe := actualHardyOperatorMultiplier_eval Gop (columnOp_diffOn hG) 17 (by norm_num) hGop
  have hMFe := actualHardyRowMultiplier_eval F hF 1 (by norm_num) hbound
  have hMTe := actualHardyRowMultiplier_eval T (columnOp_diffOn hτ) 1 (by norm_num) hT
  have he : MT=MF.comp MG := by
    ext u : 1
    apply hardyEval_injective
    intro z hz
    rw [ContinuousLinearMap.comp_apply,hMTe u ⟨z,hz⟩,hMFe (MG u) ⟨z,hz⟩,hMGe u ⟨z,hz⟩]
    simp [T,Gop,columnOp_apply,map_smul,hEq z hz]
  intro u
  change ‖MT.adjoint u‖^2≤_
  rw [he,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,← rowHardy_radial_norm_sq hF hrad hbound]
  have hN : ‖MG.adjoint‖≤17 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact actualHardyOperatorMultiplier_norm Gop (columnOp_diffOn hG) 17 (by norm_num) hGop
  have H := pow_le_pow_left₀ (norm_nonneg _) (MG.adjoint.le_of_opNorm_le hN (MF.adjoint u)) 2
  simpa [MF,mul_pow,show (17:ℝ)^2=289 by norm_num] using H

end
end R427
