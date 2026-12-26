import R427.GeneralCommonBlocks
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem exists_bounded_linear_of_combination (x : I → E) (y : I → F) (C : ℝ) (hC : 0≤C)
    (h : ∀ a : I→₀ℂ,‖Finsupp.linearCombination ℂ y a‖≤C*‖Finsupp.linearCombination ℂ x a‖) :
    ∃ V : E →L[ℂ] F, ‖V‖≤C ∧ ∀ i,V (x i)=y i := by
  classical
  let X := Finsupp.linearCombination ℂ x
  let Y := Finsupp.linearCombination ℂ y
  have hn : ∀ a, ‖Y a‖≤C*‖X a‖ := h
  have hker : (LinearMap.ker X) ≤ (LinearMap.ker Y) := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    exact norm_eq_zero.mp (le_antisymm (by simpa [ha] using hn a) (norm_nonneg _))
  let D := LinearMap.range X
  let L : D →ₗ[ℂ] F := ((LinearMap.ker X).liftQ Y hker).comp X.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ a : I →₀ ℂ, L (⟨X a,⟨a,rfl⟩⟩ : D)=Y a := by
    intro a
    have H : X.quotKerEquivRange (Submodule.Quotient.mk a)=(⟨X a,⟨a,rfl⟩⟩ : D) :=
      Subtype.ext (X.quotKerEquivRange_apply_mk a)
    unfold L
    rw [← H,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,Submodule.liftQ_apply]
  have hLnorm : ∀ a : D, ‖L a‖≤C*‖a‖ := by
    rintro ⟨a,b,rfl⟩
    rw [hL]
    exact hn b
  let Lc : D →L[ℂ] F := L.mkContinuous C hLnorm
  have hLc : ‖Lc‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hC hLnorm
  let M := D.topologicalClosure
  letI : CompleteSpace M := D.isClosed_topologicalClosure.completeSpace_coe
  let incIso : D →ₗᵢ[ℂ] M := {
    toLinearMap := Submodule.inclusion D.le_topologicalClosure
    norm_map' := fun a=>rfl }
  let inc := incIso.toContinuousLinearMap
  have hden : DenseRange inc := by
    intro a
    rw [closure_subtype]
    have hr : (Subtype.val : M → E) '' Set.range inc = (D:Set E) := by
      ext b
      constructor
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact x.prop
      · intro hb
        exact ⟨inc ⟨b,hb⟩,⟨⟨b,hb⟩,rfl⟩,rfl⟩
    rw [hr]
    exact a.prop
  have hi : IsUniformInducing inc := incIso.isometry.isUniformInducing
  let Le := Lc.extend inc hden hi
  have hLe : ‖Le‖≤C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro a
    refine hden.induction_on (p := fun x : M => ‖Le x‖≤C*‖x‖) a
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro b
    rw [show Le (inc b)=Lc b from ContinuousLinearMap.extend_eq _ _ _ _ _]
    change ‖L b‖ ≤ _
    exact hLnorm b
  refine ⟨Le.comp M.orthogonalProjection,?_,?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul hLe M.orthogonalProjection_norm_le (norm_nonneg M.orthogonalProjection) hC)
  · intro i
    let z : D := ⟨X (Finsupp.single i 1),⟨Finsupp.single i 1,rfl⟩⟩
    have hz : (z:E)=x i := by simp [z,X,Finsupp.linearCombination_single]
    rw [← hz,ContinuousLinearMap.comp_apply]
    have hp : M.orthogonalProjection (z:E)=inc z :=
      M.orthogonalProjection_mem_subspace_eq_self (inc z)
    rw [hp,show Le (inc z)=Lc z from ContinuousLinearMap.extend_eq _ _ _ _ _]
    change L z=y i
    rw [show L z=Y (Finsupp.single i 1) from hL _]
    simp [Y,Finsupp.linearCombination_single]

end
end R427
