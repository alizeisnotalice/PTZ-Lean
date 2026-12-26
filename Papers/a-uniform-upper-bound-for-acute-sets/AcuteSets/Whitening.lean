import AcuteSets.WhiteningTransport
import AcuteSets.ActualPolytope
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
namespace AcuteSets
open MeasureTheory Set
open scoped InnerProductSpace Matrix Pointwise BigOperators ENNReal
variable {d : ℕ}

/-- A true positive-volume compact body has an actual invertible linear
whitening change of coordinates with identity directional second moments.
This is constructed from its integral matrix factor, not a free whitening
operator. For symmetric bodies mean zero is derived below. -/
theorem exists_whitening {C : Set (Point d)} (hC : IsCompact C) (hpos : 0<volume.real C) :
    ∃ W : Point d ≃L[ℝ] Point d,
      ∀ v : Point d, directionalMoment (W '' C) v=‖v‖^2 := by
  obtain ⟨B,hB,hfac⟩ := momentMatrix_factor hC hpos
  have hBi : Function.Injective B.mulVecLin := Matrix.mulVec_injective_of_isUnit hB
  let F0 := (LinearEquiv.ofBijective B.mulVecLin
    ⟨hBi,LinearMap.injective_iff_surjective.mp hBi⟩).toContinuousLinearEquiv
  let F : Point d ≃L[ℝ] Point d := ((coord d).trans F0).trans (coord d).symm
  have hF (x : Point d) : coord d (F x)=B *ᵥ coord d x := by
    change coord d ((coord d).symm (B *ᵥ coord d x))=B *ᵥ coord d x
    exact (coord d).apply_symm_apply _
  have hm (x : Point d) : directionalMoment C x=‖F x‖^2 := by
    rw [←momentMatrix_quadratic hC,hfac,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose,star_star]
    rw [←real_inner_self_eq_norm_sq]
    simp only [dotProduct,Pi.star_apply,star_trivial,PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real]
    congr 1
  let W := secondEquiv F (lam:=1) zero_lt_one
  refine ⟨W,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := F.surjective v
  rw [transported_secondMoment]
  have hpair (x : Point d) : ⟪F w,W x⟫_ℝ=⟪w,x⟫_ℝ := by
    change ⟪F w,secondEquiv F (lam:=1) zero_lt_one x⟫_ℝ=⟪w,x⟫_ℝ
    rw [secondEquiv_apply,secondMap_pair,one_mul]
  simp_rw [hpair,normalizedBody_secondMoment]
  exact hm w

/-- Symmetric compact bodies actually admit the manuscript's mean-zero,
identity-covariance coordinates. The law is normalized Lebesgue on the
image body, and the second statement is the exact centered directional
variance identity for all directions, not just coordinate vectors. -/
theorem exists_symmetric_whitening {C : Set (Point d)} (hC : IsCompact C)
    (hpos : 0<volume.real C) (hSym : -C=C) :
    ∃ W : Point d ≃L[ℝ] Point d, ∀ v : Point d,
      (∫ x, ⟪v,x⟫_ℝ ∂normalizedBody (W '' C))=0 ∧
      (∫ x, (⟪v,x⟫_ℝ-(∫ z, ⟪v,z⟫_ℝ ∂normalizedBody (W '' C)))^2
        ∂normalizedBody (W '' C))=‖v‖^2 := by
  obtain ⟨W,hW⟩ := exists_whitening hC hpos
  have hsym : -(W '' C)=W '' C := by
    ext x; constructor
    · intro hx
      have hnx : -x∈W '' C := by simpa using hx
      obtain ⟨y,hy,he⟩ := hnx
      have hny : -y∈C := by rw [←hSym]; simpa using hy
      exact ⟨-y,hny,by rw [map_neg,he,neg_neg]⟩
    · rintro ⟨y,hy,rfl⟩
      have hny : -y∈C := by rw [←hSym]; simpa using hy
      have hx : -(W y)∈W '' C := ⟨-y,hny,map_neg W y⟩
      simpa using hx
  refine ⟨W,fun v => ⟨normalizedBody_mean_zero hsym v,?_⟩⟩
  rw [normalizedBody_mean_zero hsym v]
  simp only [sub_zero,normalizedBody_secondMoment]
  exact hW v

end AcuteSets
