import AcuteSets.ActualStatement
import R193.ActualPrekopaLeindler

noncomputable section
namespace AcuteSets
open MeasureTheory Set
open scoped Pointwise ENNReal

/-- The standard linear equivalence between Euclidean coordinates and
ordinary finite real products. We use the actual volume-preserving equivalence,
not an assumed equality of volumes. -/
def coord (d : ℕ) : Point d ≃L[ℝ] R193.Actual.RealCoords d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

theorem coord_preserving (d : ℕ) : MeasurePreserving (coord d) volume volume :=
  PiLp.volume_preserving_equiv (Fin d)

theorem coord_image_eq_preimage {d : ℕ} (S : Set (Point d)) :
    (EuclideanSpace.measurableEquiv (Fin d)).symm ⁻¹' S = coord d '' S := by
  ext x
  constructor
  · intro hx
    change (coord d).symm x ∈ S at hx
    exact ⟨(coord d).symm x,hx,(coord d).apply_symm_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    change (coord d).symm (coord d y) ∈ S
    rwa [(coord d).symm_apply_apply]

theorem coord_volume {d : ℕ} {S : Set (Point d)} (hS : MeasurableSet S) :
    volume (coord d '' S)=volume S := by
  rw [←coord_image_eq_preimage]
  exact (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm.measure_preimage
    hS.nullMeasurableSet

theorem coord_image_volume {d : ℕ} {S : Set (Point d)} (hS : MeasurableSet S) :
    volume.real (coord d '' S)=volume.real S := by
  rw [measureReal_def,measureReal_def,coord_volume hS]

theorem coord_mix {d : ℕ} (a b : ℝ) (S T : Set (Point d)) :
    coord d '' (a • S+b • T)=a • (coord d '' S)+b • (coord d '' T) := by
  ext x
  constructor
  · rintro ⟨v,⟨s,⟨p,hp,rfl⟩,t,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
    exact ⟨a • coord d p,⟨coord d p,⟨p,hp,rfl⟩,rfl⟩,
      b • coord d q,⟨coord d q,⟨q,hq,rfl⟩,rfl⟩,by simp⟩
  · rintro ⟨s,⟨p,⟨p',hp,rfl⟩,rfl⟩,t,⟨q,⟨q',hq,rfl⟩,rfl⟩,rfl⟩
    refine ⟨a • p'+b • q',?_,by simp⟩
    exact add_mem_add (smul_mem_smul_set hp) (smul_mem_smul_set hq)

/-- The multiplicative BM inequality for actual measurable Euclidean sets.
This is the precise form sufficient for all log-concavity and equal-volume
half-difference steps of the manuscript. It imports the accepted R193
Prékopa–Leindler proof, and supplies the genuine transported hypotheses. -/
theorem BM_mul_euclidean {d : ℕ} {A B C : Set (Point d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) (h : a • A+b • B⊆C) :
    volume A ^ a * volume B ^ b ≤ volume C := by
  have hA' := (coord d).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA
  have hB' := (coord d).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hB
  have hC' := (coord d).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hC
  have h' : a • (coord d '' A)+b • (coord d '' B)⊆coord d '' C := by
    rw [←coord_mix]
    exact image_subset _ h
  have hh := R193.Actual.actual_BM_mul hA' hB' hC' ha hb hab h'
  change volume (coord d '' A) ^ a * volume (coord d '' B) ^ b ≤ volume (coord d '' C) at hh
  rwa [coord_volume hA,coord_volume hB,coord_volume hC] at hh

end AcuteSets
