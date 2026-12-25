import R248.ActualSphereMeasure
namespace R248.Actual
open MeasureTheory Set Metric
open scoped ENNReal NNReal Pointwise RealInnerProductSpace
noncomputable section

lemma orthogonal_preserves_volume {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving U volume volume := by
  let b:=stdOrthonormalBasis ℝ (Space d)
  let c:=b.map U
  have h:=c.measurePreserving_repr_symm.comp b.measurePreserving_repr
  have he : (c.repr.symm ∘ b.repr) = U := by
    funext x
    change U (b.repr.symm (b.repr x))=U x
    simp
  rwa [he] at h

def sphereIsometry {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) : UnitSphere d ≃ᵐ UnitSphere d where
  toFun u:=⟨U u.1,mem_sphere_zero_iff_norm.mpr (by rw [U.norm_map,sphere_unit_norm])⟩
  invFun u:=⟨U.symm u.1,mem_sphere_zero_iff_norm.mpr (by rw [U.symm.norm_map,sphere_unit_norm])⟩
  left_inv u:= by ext; simp
  right_inv u:=by ext; simp
  measurable_toFun:=(Continuous.subtype_mk (U.continuous.comp continuous_subtype_val) _).measurable
  measurable_invFun:=(Continuous.subtype_mk (U.symm.continuous.comp continuous_subtype_val) _).measurable

lemma sphereIsometry_val {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) (u:UnitSphere d):
    (sphereIsometry U u:Space d)=U (u:Space d):=rfl

lemma sphereIsometry_cone_preimage {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) (s:Set (UnitSphere d)):
    Ioo (0:ℝ) 1 • (Subtype.val '' (sphereIsometry U ⁻¹' s)) =
      U ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨r,hr,U u.1,⟨sphereIsometry U u,hu,rfl⟩,?_⟩
    rw [map_smul]
  · rintro ⟨r,hr,y,⟨v,hv,rfl⟩,h⟩
    let u:= (sphereIsometry U).symm v
    refine ⟨r,hr,u.1,⟨u,by simpa [u] using hv,rfl⟩,?_⟩
    apply U.injective
    rw [map_smul]
    have he:U u.1=v.1:=congrArg Subtype.val ((sphereIsometry U).apply_symm_apply v)
    rw [he]
    exact h

lemma sphereSurface_invariant {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (sphereIsometry U) (sphereSurface d) (sphereSurface d) := by
  refine ⟨(sphereIsometry U).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (sphereIsometry U).measurable hs]
  unfold sphereSurface
  rw [Measure.toSphere_apply' _ ((sphereIsometry U).measurable hs),
    Measure.toSphere_apply' _ hs,sphereIsometry_cone_preimage]
  congr 1
  have hU:=orthogonal_preserves_volume U
  have hcone : MeasurableSet (Ioo (0:ℝ) 1 • (Subtype.val '' s) : Set (Space d)) := by
    have he : (Ioo (0:ℝ) 1 • (Subtype.val '' s) : Set (Space d)) =
        Subtype.val '' (homeomorphUnitSphereProd (Space d) ⁻¹'
          (s ×ˢ Iio ⟨(1:ℝ),Set.mem_Ioi.2 one_pos⟩)) := by
      rw [← Homeomorph.image_symm, image_image]
      ext x
      constructor
      · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
        refine ⟨(v,⟨r,hr.1⟩),⟨hv,hr.2⟩,rfl⟩
      · rintro ⟨⟨v,r⟩,⟨hv,hr⟩,rfl⟩
        exact ⟨r.1,⟨r.2,hr⟩,v.1,⟨v,hv,rfl⟩,rfl⟩
    rw [he]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
      ((homeomorphUnitSphereProd (Space d)).measurable (hs.prod measurableSet_Iio))
  exact hU.measure_preimage hcone.nullMeasurableSet

end
end R248.Actual
