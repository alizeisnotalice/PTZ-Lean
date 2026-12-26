import R427.ActualKernel
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-! Genuine Hilbert realization of an arbitrary positive Hermitian kernel.
The Gram seminorm is quotiented and completed, with no realization hypothesis. -/
namespace R427
open scoped BigOperators ComplexInnerProductSpace
open Finset Complex

noncomputable section

universe u
variable {I : Type u}
local notation "conj" => starRingEnd ℂ

def gramForm (K : I → I → ℂ) (u v : I →₀ ℂ) : ℂ :=
  u.sum fun i r => v.sum fun j s => conj r * K i j * s

lemma gramForm_add_left (K : I → I → ℂ) (u v w : I →₀ ℂ) :
    gramForm K (u+v) w = gramForm K u w + gramForm K v w := by
  unfold gramForm
  apply Finsupp.sum_add_index'
  · intro i; simp
  · intro i a b
    simp only [map_add,add_mul,Finsupp.sum_add]

lemma gramForm_smul_left (K : I → I → ℂ) (u v : I →₀ ℂ) (c : ℂ) :
    gramForm K (c • u) v = conj c * gramForm K u v := by
  unfold gramForm
  rw [Finsupp.sum_smul_index']
  · simp only [smul_eq_mul,map_mul]
    rw [Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro i hi
    rw [Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro j hj
    ring
  · intro i; simp

lemma gramForm_hermitian (K : I → I → ℂ)
    (h : ∀ i j,conj (K j i) = K i j) (u v : I →₀ ℂ) :
    conj (gramForm K v u) = gramForm K u v := by
  classical
  unfold gramForm Finsupp.sum
  simp only [map_sum,map_mul,starRingEnd_self_apply,h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

lemma gramForm_single (K : I → I → ℂ) (i j : I) :
    gramForm K (Finsupp.single i 1) (Finsupp.single j 1) = K i j := by
  unfold gramForm
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem exists_gram_realization (K : I → I → ℂ)
    (hHerm : ∀ i j, conj (K j i)=K i j)
    (hPos : ∀ u : I →₀ ℂ, 0 ≤ (gramForm K u u).re) :
    ∃ (H : Type u) (nH : NormedAddCommGroup H)
      (iH : @InnerProductSpace ℂ H _ nH.toSeminormedAddCommGroup)
      (_ : @CompleteSpace H nH.toMetricSpace.toUniformSpace),
      ∃ v : I → H, ∀ i j, @inner ℂ H iH.toInner (v i) (v j) = K i j := by
  classical
  let E := I →₀ ℂ
  letI core : PreInnerProductSpace.Core ℂ E := {
    inner := gramForm K
    conj_inner_symm := gramForm_hermitian K hHerm
    re_inner_nonneg := hPos
    add_left := gramForm_add_left K
    smul_left := gramForm_smul_left K }
  letI nE : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI iE : InnerProductSpace ℂ E := {
    toNormedSpace := InnerProductSpace.Core.toSeminormedSpace
    inner := gramForm K
    norm_sq_eq_re_inner := by
      intro x
      change Real.sqrt (gramForm K x x).re ^ 2 = _
      exact Real.sq_sqrt (hPos x)
    conj_inner_symm := gramForm_hermitian K hHerm
    add_left := gramForm_add_left K
    smul_left := gramForm_smul_left K }
  let H := UniformSpace.Completion (SeparationQuotient E)
  refine ⟨H,inferInstance,inferInstance,inferInstance,
    fun i=>((SeparationQuotient.mk (Finsupp.single i (1:ℂ)) : SeparationQuotient E) : H),?_⟩
  intro i j
  rw [UniformSpace.Completion.inner_coe,SeparationQuotient.inner_mk_mk]
  exact gramForm_single K i j

section EqualGrams
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma inner_combination_eq (x : I → E) (a b : I →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ x a, Finsupp.linearCombination ℂ x b⟫ =
      gramForm (fun i j=>⟪x i,x j⟫) a b := by
  simp only [Finsupp.linearCombination_apply,gramForm,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

/-- The actual contraction extending equal Gram data, constructed by quotienting
the algebraic span, taking the continuous dense extension, and projecting
orthogonally onto the closed source span. -/
theorem exists_contraction_of_equal_gram (x : I → E) (y : I → F)
    (h : ∀ i j, ⟪x i,x j⟫=⟪y i,y j⟫) :
    ∃ V : E →L[ℂ] F, ‖V‖≤1 ∧ ∀ i,V (x i)=y i := by
  classical
  let X := Finsupp.linearCombination ℂ x
  let Y := Finsupp.linearCombination ℂ y
  have hn : ∀ a, ‖X a‖=‖Y a‖ := by
    intro a
    have hinner : ⟪X a,X a⟫=⟪Y a,Y a⟫ := by
      simp only [X,Y,inner_combination_eq,h]
    have he := congrArg Complex.re hinner
    change (RCLike.re : ℂ→ℝ) ⟪X a,X a⟫ = (RCLike.re : ℂ→ℝ) ⟪Y a,Y a⟫ at he
    rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),← InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)] at he
    nlinarith [norm_nonneg (X a),norm_nonneg (Y a)]
  have hker : (LinearMap.ker X) ≤ (LinearMap.ker Y) := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    exact norm_eq_zero.mp (by rw [← hn a,ha,norm_zero])
  let D := LinearMap.range X
  let L : D →ₗ[ℂ] F := ((LinearMap.ker X).liftQ Y hker).comp X.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ a : I →₀ ℂ, L (⟨X a,⟨a,rfl⟩⟩ : D)=Y a := by
    intro a
    have H : X.quotKerEquivRange (Submodule.Quotient.mk a)=(⟨X a,⟨a,rfl⟩⟩ : D) :=
      Subtype.ext (X.quotKerEquivRange_apply_mk a)
    unfold L
    rw [← H,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,Submodule.liftQ_apply]
  have hLnorm : ∀ a : D, ‖L a‖=‖a‖ := by
    rintro ⟨a,b,rfl⟩
    rw [hL]
    exact (hn b).symm
  let Lc : D →L[ℂ] F := L.mkContinuous 1 (fun a=>by rw [hLnorm,one_mul])
  have hLc : ‖Lc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun a=>by change ‖L a‖≤_; rw [hLnorm,one_mul])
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
  have hLe : ‖Le‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro a
    refine hden.induction_on (p := fun x : M => ‖Le x‖≤1*‖x‖) a
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro b
    rw [show Le (inc b)=Lc b from ContinuousLinearMap.extend_eq _ _ _ _ _]
    change ‖L b‖ ≤ _
    rw [hLnorm,one_mul]
    rfl
  refine ⟨Le.comp M.orthogonalProjection,?_,?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul hLe M.orthogonalProjection_norm_le (norm_nonneg M.orthogonalProjection) (by norm_num))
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

end EqualGrams

end
end R427
