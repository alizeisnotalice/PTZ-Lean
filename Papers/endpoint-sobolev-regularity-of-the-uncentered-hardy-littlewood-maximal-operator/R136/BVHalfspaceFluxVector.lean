import R136.BVHalfspaceFlux
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

theorem halfspaceFlux_transverse {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)))
    {i j:Fin (n+1)} (hij:i≠j) (a b:ℝ)
    {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ):
    (∫ y,stepReal a b (B i) y*fderiv ℝ φ y (B j))=0:=by
  have hI:=local_test_product_integrable (stepReal_local a b (B i)) φ (hφ.of_le (by norm_num)) hK (B j)
  rw [integral_affine_line_sections B j 0 hI]
  obtain ⟨k,hk⟩:=Fin.exists_succAbove_eq hij
  have H:(fun z:Fin n→ℝ=>∫ t:ℝ,stepReal a b (B i) (0+lineChart B j (0,z)+t•B j)*
    fderiv ℝ φ (0+lineChart B j (0,z)+t•B j) (B j))=fun _=>0:=by
    funext z
    simp only [zero_add,←lineChart_affine B j]
    have hStep(t:ℝ):stepReal a b (B i) (lineChart B j (t,z))=(if 0<z k then b else a):=by
      rw [←hk]
      unfold stepReal highHalf; simp only [mem_setOf_eq,_root_.sub_zero,lineChart_inner_other B j t z k]
    simp_rw [hStep]
    rw [integral_const_mul,(lineChart_test_integrals B j z (hφ.of_le (by norm_num)) hK).1,mul_zero]
  rw [H,integral_zero]

theorem halfspaceFlux_vector {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (a b:ℝ) {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (v:BVSpace (n+1)):
    -(∫ y,stepReal a b (B i) y*fderiv ℝ φ y v)=(b-a)*@inner ℝ _ _ (B i) v*
      (∫ z:Fin n→ℝ,φ (lineChart B i (0,z))):=by
  have hV:v=∑ j:Fin (n+1),(@inner ℝ _ _ (B j) v)•B j:=by
    simpa only [B.repr_apply_apply] using (B.sum_repr v).symm
  have hF:(fun y=>stepReal a b (B i) y*fderiv ℝ φ y v)=
    fun y=>∑ j:Fin (n+1),(@inner ℝ _ _ (B j) v)*(stepReal a b (B i) y*fderiv ℝ φ y (B j)):=by
    funext y
    nth_rw 1 [hV]
    rw [_root_.map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul];ring
  have hI(j:Fin (n+1)):Integrable (fun y=>(@inner ℝ _ _ (B j) v)*(stepReal a b (B i) y*fderiv ℝ φ y (B j))) volume:=
    (local_test_product_integrable (stepReal_local a b (B i)) φ (hφ.of_le (by norm_num)) hK (B j)).const_mul _
  rw [hF,integral_finset_sum _ (fun j _=>hI j)]
  simp_rw [integral_const_mul]
  have H:∑ j:Fin (n+1),(@inner ℝ _ _ (B j) v)*(∫ y,stepReal a b (B i) y*fderiv ℝ φ y (B j))=
    (@inner ℝ _ _ (B i) v)*(∫ y,stepReal a b (B i) y*fderiv ℝ φ y (B i)):=by
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [halfspaceFlux_transverse B (Ne.symm hj) a b hφ hK,mul_zero]
    · simp
  rw [H]
  have H':=halfspaceFlux_normal B i a b hφ hK
  linarith [congrArg (fun z:ℝ=>@inner ℝ _ _ (B i) v*z) H']

end
end R136
