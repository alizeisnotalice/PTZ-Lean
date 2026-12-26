import AcuteSets.ChordLoss

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped Pointwise ENNReal InnerProductSpace
variable {n : ℕ}

theorem basisCoords_image_volume (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    {A : Set (Point (n+1))} (hA : MeasurableSet A) :
    volume (basisCoords B '' A)=volume A := by
  have h := (basisCoords_preserving B).measure_preimage
    ((basisCoords B).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hA).nullMeasurableSet
  change volume ((basisCoords B) ⁻¹' (basisCoords B '' A))=volume (basisCoords B '' A) at h
  rw [Set.preimage_image_eq _ (basisCoords B).injective] at h
  exact h.symm

theorem basisCoords_shift (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (C : Set (Point (n+1))) (v : Point (n+1)) {a : ℝ} (t : ℝ)
    (hv : v=a • B 0) :
    basisCoords B '' shiftedBody C v t=coordShift (basisCoords B '' C) (t*a) := by
  have he : basisCoords B (t • v)=realCons (t*a) 0 := by
    rw [hv,smul_smul,map_smul,basisCoords_normal]
    funext i;refine Fin.cases ?_ (fun j=>?_) i
    · change t*a*1=t*a;ring
    · change t*a*0=0;ring
  ext z;constructor
  · rintro ⟨x,⟨y,hy,w,hw,rfl⟩,rfl⟩
    have hy' := mem_singleton_iff.mp hy
    subst y
    exact ⟨realCons (t*a) 0,mem_singleton _,basisCoords B w,mem_image_of_mem _ hw,by rw [map_add,he]⟩
  · rintro ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
    have hx' := mem_singleton_iff.mp hx
    subst x
    exact ⟨t • v+y,⟨t • v,mem_singleton _,y,hy,rfl⟩,by rw [map_add,he]⟩

theorem basisCoords_halfDiff_subset (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    {E C : Set (Point (n+1))} (hEC : (1/2:ℝ) • (E-E)⊆C) :
    (1/2:ℝ) • ((basisCoords B '' E)-(basisCoords B '' E))⊆basisCoords B '' C := by
  rintro z ⟨w,⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
  exact ⟨(1/2:ℝ) • (x-y),hEC (smul_mem_smul_set (sub_mem_sub hx hy)),by rw [map_smul,map_sub]⟩

/-- Literal absolute losses of E and C in actual Euclidean space, all
translation directions and all nonnegative shift amplitudes. -/
theorem chord_loss_compare {E C : Set (Point (n+1))} (hE : IsCompact E) (hC : IsCompact C)
    (hEc : Convex ℝ E) (hCc : Convex ℝ C) (hEC : (1/2:ℝ) • (E-E)⊆C)
    (v : Point (n+1)) {t : ℝ} (ht : 0≤t) :
    volume (E\shiftedBody E v t)≤volume (C\shiftedBody C v t) := by
  by_cases hv : v=0
  · subst v
    have he (A : Set (Point (n+1))) : shiftedBody A 0 t=A := by simp [shiftedBody]
    rw [he,he,diff_self,diff_self,measure_empty]
  · have hnorm : 0<‖v‖ := norm_pos_iff.mpr hv
    let e := ‖v‖⁻¹ • v
    have hen : ‖e‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnorm.le),inv_mul_cancel₀ hnorm.ne']
    obtain ⟨B,hB⟩ := exists_directional_basis hen
    have hve : v=‖v‖ • B 0 := by
      rw [hB,smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
    have hEp := hE.image (basisCoords B).continuous
    have hCp := hC.image (basisCoords B).continuous
    have hEpc : Convex ℝ (basisCoords B '' E) := hEc.linear_image (basisCoords B).toLinearMap
    have hCpc : Convex ℝ (basisCoords B '' C) := hCc.linear_image (basisCoords B).toLinearMap
    have h := coordLoss_compare hEp hCp hEpc hCpc (basisCoords_halfDiff_subset B hEC) (a:=t*‖v‖) (by positivity)
    have he (A : Set (Point (n+1))) (hA : IsCompact A) :
        volume (A\shiftedBody A v t)=volume ((basisCoords B '' A)\coordShift (basisCoords B '' A) (t*‖v‖)) := by
      rw [←basisCoords_shift B A v t hve,←Set.image_diff (basisCoords B).injective,basisCoords_image_volume B (hA.measurableSet.diff (shiftedBody_compact hA v t).measurableSet)]
    rwa [he E hE,he C hC]

end AcuteSets
