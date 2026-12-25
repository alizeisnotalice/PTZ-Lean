import R356.ActualHarmonicPolynomial
import R248.ActualSphereInvariance
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

lemma spherePartial_comp_isometry {d:ℕ} {f:Space d→ℝ} (hf:Differentiable ℝ f)
    (U:Space d≃ₗᵢ[ℝ] Space d) (i:Fin d) (x:Space d):
    spherePartial (fun y=>f (U y)) i x=
      ∑ j:Fin d,(U (sphereAxis i)) j*spherePartial f j (U x):=by
  have H:=((hf (U x)).hasFDerivAt.comp x U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  unfold spherePartial at ⊢
  change (fderiv ℝ (f ∘ U) x) (sphereAxis i)=_
  rw [H]
  change (fderiv ℝ f (U x)) (U (sphereAxis i))=_
  exact sphere_fderiv_sum f (U x) (U (sphereAxis i))

lemma spherePartial_sum_actual {ι:Type*} [Fintype ι] {d:ℕ}
    (f:ι→Space d→ℝ) (hf:∀ j,Differentiable ℝ (f j)) (i:Fin d) (x:Space d):
    spherePartial (fun y=>∑ j,f j y) i x=∑ j,spherePartial (f j) i x:=by
  unfold spherePartial
  have H:=HasFDerivAt.sum (u:=univ) (fun j _=>(hf j x).hasFDerivAt)
  rw [H.fderiv,ContinuousLinearMap.sum_apply]

lemma rotation_entry_sum {d:ℕ} (U:Space d≃ₗᵢ[ℝ] Space d) (j k:Fin d):
    ∑ i:Fin d,(U (sphereAxis i)) j*(U (sphereAxis i)) k=if j=k then 1 else 0:=by
  have H (i j:Fin d): (U (sphereAxis i)) j=(U.symm (sphereAxis j)) i:=by
    calc
      _=⟪U (sphereAxis i),sphereAxis j⟫_ℝ:=(sphereAxis_inner _ _).symm
      _=⟪U (sphereAxis i),U (U.symm (sphereAxis j))⟫_ℝ:=by rw [U.apply_symm_apply]
      _=⟪sphereAxis i,U.symm (sphereAxis j)⟫_ℝ:=U.inner_map_map _ _
      _=_:=by rw [real_inner_comm,sphereAxis_inner]
  simp_rw [H]
  have HE:∑ i:Fin d,(U.symm (sphereAxis j)) i*(U.symm (sphereAxis k)) i=
      ⟪U.symm (sphereAxis j),U.symm (sphereAxis k)⟫_ℝ:=by
    rw [PiLp.inner_apply]
    congr 1
    funext i
    rw [real_inner_comm,RCLike.inner_apply]
    simp
  rw [HE,U.symm.inner_map_map,sphereAxis_inner]
  unfold sphereAxis
  by_cases h:j=k
  · subst k; simp
  · simp [h,Ne.symm h]

theorem sphereLaplacian_comp_isometry {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f)
    (U:Space d≃ₗᵢ[ℝ] Space d) (x:Space d):
    sphereLaplacian (fun y=>f (U y)) x=sphereLaplacian f (U x):=by
  have hD: Differentiable ℝ f:=hf.differentiable (by simp)
  have hD' (j:Fin d):Differentiable ℝ (spherePartial f j):=(spherePartial_contDiff hf j).differentiable (by simp)
  unfold sphereLaplacian
  have hInner (i:Fin d):spherePartial (spherePartial (fun y=>f (U y)) i) i x=
    ∑ j:Fin d,(U (sphereAxis i)) j*∑ k:Fin d,(U (sphereAxis i)) k*spherePartial (spherePartial f j) k (U x):=by
      have H:spherePartial (fun y=>f (U y)) i=fun y=>∑ j:Fin d,(U (sphereAxis i)) j*spherePartial f j (U y):=
        funext (spherePartial_comp_isometry hD U i)
      rw [H]
      have hDiff:∀ j:Fin d,Differentiable ℝ (fun y=> (U (sphereAxis i)) j*spherePartial f j (U y)):=fun j=>
        ((differentiable_const _).mul ((hD' j).comp U.differentiable))
      rw [spherePartial_sum_actual _ hDiff]
      apply sum_congr rfl
      intro j _
      have hSub:DifferentiableAt ℝ (fun y:Space d=>spherePartial f j (U y)) x:=((hD' j).comp U.differentiable) x
      rw [spherePartial_const_mul hSub _ i,spherePartial_comp_isometry (hD' j) U i x]
  simp_rw [hInner]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  calc
    _=∑ k:Fin d,(∑ i:Fin d,(U (sphereAxis i)) j*(U (sphereAxis i)) k)*spherePartial (spherePartial f j) k (U x):=by
      apply sum_congr rfl;intro k _;rw [sum_mul]
      apply sum_congr rfl;intro i _;ring
    _=_:=by simp_rw [rotation_entry_sum,ite_mul,one_mul,zero_mul];simp

theorem sphereHarmonic_comp_isometry {d k:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (U:Space d≃ₗᵢ[ℝ] Space d):SphereHarmonic k (fun x=>f (U x)):=by
  refine ⟨⟨hf.1.smooth.comp U.toContinuousLinearEquiv.contDiff,?_⟩,?_⟩
  · intro r hr x
    rw [map_smul,hf.1.scale r hr]
  · intro x
    rw [sphereLaplacian_comp_isometry hf.1.smooth U,hf.2]

end
end R356.Actual
