import R136.SmoothTestL2
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.CompactlySupported
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1600000

def compactToBounded {X:Type*} [TopologicalSpace X] (f:C_c(X,ℝ)):X→ᵇℝ:=by
  let B:=Classical.choose (f.hasCompactSupport.exists_bound_of_continuous f.continuous)
  have hB:∀ x,‖f x‖≤B:=Classical.choose_spec (f.hasCompactSupport.exists_bound_of_continuous f.continuous)
  exact BoundedContinuousFunction.mkOfBound ⟨f,f.continuous⟩ (2*B)
    (BoundedContinuousFunction.dist_le_two_norm' hB)

@[simp] lemma compactToBounded_apply {X:Type*} [TopologicalSpace X] (f:C_c(X,ℝ)) (x:X):
    compactToBounded f x=f x:=rfl

def compactToBoundedLinear {X:Type*} [TopologicalSpace X]:C_c(X,ℝ)→ₗ[ℝ] (X→ᵇℝ) where
  toFun:=compactToBounded
  map_add' f g:=by ext x;rfl
  map_smul' c f:=by ext x;rfl

def BVTestCc {d:ℕ}:BVTestSpace d→ₗ[ℝ] C_c(BVSpace d,ℝ) where
  toFun f:=⟨⟨f,f.2.1.continuous⟩,f.2.2⟩
  map_add' f g:=by ext x;rfl
  map_smul' c f:=by ext x;rfl

theorem linear_action_extend_from_range {V W:Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T:V→ₗ[ℝ] W) (A:V→ₗ[ℝ] ℝ) {C:ℝ} (hC:0≤C) (hB:∀ φ:V,‖A φ‖≤C*‖T φ‖):
    ∃ E:W→L[ℝ] ℝ,‖E‖≤C ∧ ∀ φ:V,E (T φ)=A φ:=by
  have hk:LinearMap.ker T≤LinearMap.ker A:=by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have hb:=hB φ
    rw [hφ,norm_zero,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  let Q:LinearMap.range T→ₗ[ℝ] ℝ:=((LinearMap.ker T).liftQ A hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hQ(φ:V):Q ⟨T φ,LinearMap.mem_range_self _ _⟩=A φ:=by simp [Q]
  have hQB(ψ:LinearMap.range T):‖Q ψ‖≤C*‖ψ‖:=by
    obtain ⟨φ,hφ⟩:=ψ.2
    have he:ψ=⟨T φ,LinearMap.mem_range_self _ _⟩:=Subtype.ext hφ.symm
    rw [he,hQ]
    exact hB φ
  obtain ⟨E,hE,hEn⟩:=Real.exists_extension_norm_eq (LinearMap.range T) (Q.mkContinuous C hQB)
  refine ⟨E,hEn.trans_le (Q.mkContinuous_norm_le hC hQB),?_⟩
  intro φ
  rw [←hQ φ]
  exact hE ⟨T φ,LinearMap.mem_range_self _ _⟩

theorem BVTestAction_sup_extension {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (v:BVSpace d) {C:ℝ} (hC:0≤C)
    (hBound:∀ φ:BVTestSpace d,∀ B:ℝ,0≤B→(∀ x,|φ.1 x|≤B)→‖BVTestAction u hu v φ‖≤C*B):
    ∃ L:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ,
      (∀ f:C_c(BVSpace d,ℝ),∀ B:ℝ,0≤B→(∀ x,|f x|≤B)→|L f|≤C*B) ∧
      ∀ φ:BVTestSpace d,L (BVTestCc φ)=BVTestAction u hu v φ:=by
  let T:BVTestSpace d→ₗ[ℝ] (BVSpace d→ᵇℝ):=compactToBoundedLinear.comp BVTestCc
  let A:=BVTestAction u hu v
  have hB(φ:BVTestSpace d):‖A φ‖≤C*‖T φ‖:=by
    apply hBound φ _ (norm_nonneg _)
    intro x
    change ‖(T φ) x‖≤‖T φ‖
    exact (T φ).norm_coe_le_norm x
  obtain ⟨E,hEbound,hE⟩:=linear_action_extend_from_range T A hC hB
  let L:=E.toLinearMap.comp compactToBoundedLinear
  refine ⟨L,?_,?_⟩
  · intro f B hB hb
    change ‖E (compactToBounded f)‖ ≤ C*B
    have hfb:‖compactToBounded f‖≤B:=(BoundedContinuousFunction.norm_le hB).mpr
      (fun x=>by simpa only [compactToBounded_apply,Real.norm_eq_abs] using hb x)
    exact (E.le_opNorm _).trans (mul_le_mul hEbound hfb (norm_nonneg _) hC)
  · intro φ
    change E (T φ)=A φ
    exact hE φ

end
end R136
