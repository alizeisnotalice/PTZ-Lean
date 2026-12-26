import AcuteSets.HeatScale

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

def secondOuter (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) : Set (Point (n+1)) :=
  secondMap W lam '' outerBody S

def packCell (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (p : Point (n+1)) :=
  ({secondMap W lam p}:Set (Point (n+1)))+secondBody W lam S

def packingUnion (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) : Set (Point (n+1)) :=
  ⋃ p : ↥S,packCell W lam S p

def openPacking (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) : Set (Point (n+1)) :=
  ⋃ p : ↥S,interior (packCell W lam S p)

theorem packCell_compact (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (p : Point (n+1)) :
    IsCompact (packCell W lam S p) := isCompact_singleton.add (secondBody_compact W lam)

theorem packingUnion_compact (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) :
    IsCompact (packingUnion W lam S) := isCompact_iUnion fun p=>packCell_compact W lam S p

theorem secondOuter_compact (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) :
    IsCompact (secondOuter W lam S) := (B_compact (S:=S)).image (secondMap W lam).continuous

theorem secondOuter_convex (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) :
    Convex ℝ (secondOuter W lam S) := (B_convex (S:=S)).linear_image (secondMap W lam).toLinearMap

theorem secondBody_convex (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) :
    Convex ℝ (secondBody W lam S) := (D_convex (S:=S)).linear_image (secondMap W lam).toLinearMap

theorem packCell_convex (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (p : Point (n+1)) :
    Convex ℝ (packCell W lam S p) := (convex_singleton _).add (secondBody_convex W lam)

theorem secondOuter_volume_le (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam) :
    volume.real (secondOuter W lam S)≤volume.real (secondBody W lam S) :=
  transformed_outer_volume_le (S:=S) (secondEquiv W hlam)

theorem secondOuter_difference (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam) :
    secondOuter W lam S-secondOuter W lam S=(2:ℝ) • secondBody W lam S :=
  transformed_outer_diff (S:=S) (secondEquiv W hlam)

theorem secondOuter_half_diff (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam) :
    (1/2:ℝ) • (secondOuter W lam S-secondOuter W lam S)=secondBody W lam S := by
  rw [secondOuter_difference W hlam,smul_smul];norm_num

theorem packCell_scale_half (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam) (p : Point (n+1)) :
    packCell W lam S p=(2:ℝ) • ((secondEquiv W hlam) '' parentCell S p) := by
  rw [transformed_parentCell]
  change ({secondMap W lam p}:Set _)+secondBody W lam S=(2:ℝ) • ((1/2:ℝ) • (({secondMap W lam p}:Set _)+secondBody W lam S))
  rw [smul_smul];norm_num

theorem packingUnion_subset_outer (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam) :
    packingUnion W lam S⊆(2:ℝ) • secondOuter W lam S := by
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  rw [packCell_scale_half W hlam] at hp
  exact smul_set_mono (image_subset _ (cell_subset_B p.property)) hp

theorem packCell_pairwise (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point (n+1)))) :
    Pairwise (fun p q : ↥S=>AEDisjoint volume (packCell W lam S p) (packCell W lam S q)) := by
  intro p q hpq
  rw [packCell_scale_half W hlam,packCell_scale_half W hlam]
  have hnull := transformed_cell_inter_null (secondEquiv W hlam) hS p.property q.property (fun h=>hpq (Subtype.ext h))
  -- Scaling by positive 2 is injective and hence commutes with intersection.
  have he : (2:ℝ) • ((secondEquiv W hlam) '' parentCell S p)∩(2:ℝ) • ((secondEquiv W hlam) '' parentCell S q)=
      (2:ℝ) • (((secondEquiv W hlam) '' parentCell S p)∩((secondEquiv W hlam) '' parentCell S q)) := by
    exact (Set.image_inter (smul_right_injective (Point (n+1)) (show (2:ℝ)≠0 by norm_num))).symm
  change volume ((2:ℝ) • ((secondEquiv W hlam) '' parentCell S p)∩(2:ℝ) • ((secondEquiv W hlam) '' parentCell S q))=0
  rw [he,Measure.addHaar_smul,transformed_parentCell,transformed_parentCell,hnull,mul_zero]

theorem packCell_volume (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (p : Point (n+1)) :
    volume.real (packCell W lam S p)=volume.real (secondBody W lam S) := by
  rw [packCell,measureReal_def,volume_translate,←measureReal_def]

theorem packingUnion_volume (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point (n+1)))) :
    volume.real (packingUnion W lam S)=S.card*volume.real (secondBody W lam S) := by
  classical
  let f := fun p : ↥S=>packCell W lam S p
  have hh := measureReal_biUnion_finset₀ (μ:=(volume : Measure (Point (n+1)))) (s:=Finset.univ) (f:=f)
    (fun i _ j _ hij=>packCell_pairwise W hlam hS hij)
    (fun i _=>(packCell_compact W lam S i).measurableSet.nullMeasurableSet)
    (fun i _=>(packCell_compact W lam S i).measure_ne_top)
  change volume.real (⋃ p∈Finset.univ,f p)=_ at hh
  rw [show (⋃ p∈(Finset.univ:Finset ↥S),f p)=packingUnion W lam S by simp [packingUnion,f]] at hh
  rw [hh]
  simp_rw [f,packCell_volume]
  simp

theorem packCell_open_ae (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (p : Point (n+1)) :
    packCell W lam S p=ᵐ[(volume : Measure (Point (n+1)))] interior (packCell W lam S p) := by
  have h := (packCell_convex W lam S p).addHaar_frontier volume
  rw [frontier,(packCell_compact W lam S p).isClosed.closure_eq] at h
  exact ae_eq_set.mpr ⟨h,by rw [diff_eq_empty.mpr interior_subset,measure_empty]⟩

theorem packingUnion_open_ae (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) :
    packingUnion W lam S=ᵐ[(volume : Measure (Point (n+1)))] openPacking W lam S := by
  unfold packingUnion openPacking
  have hae : ∀ᵐ x ∂(volume : Measure (Point (n+1))),∀ p : ↥S,x∈packCell W lam S p↔x∈interior (packCell W lam S p) := by
    rw [ae_all_iff]
    intro p
    filter_upwards [packCell_open_ae W lam (S:=S) p] with x hx
    exact Iff.of_eq hx
  filter_upwards [hae] with x hx
  apply propext
  change x∈(⋃ p : ↥S,packCell W lam S p) ↔ x∈(⋃ p : ↥S,interior (packCell W lam S p))
  simp only [mem_iUnion]
  exact exists_congr hx

theorem mem_packCell_iff (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (p x : Point (n+1)) :
    x∈packCell W lam S p↔x-secondMap W lam p∈secondBody W lam S := by
  constructor
  · rintro ⟨u,hu,y,hy,rfl⟩
    have heu := mem_singleton_iff.mp hu;subst u
    change secondMap W lam p+y-secondMap W lam p∈secondBody W lam S
    rwa [add_sub_cancel_left]
  · intro hx
    exact ⟨secondMap W lam p,mem_singleton _,x-secondMap W lam p,hx,by change secondMap W lam p+(x-secondMap W lam p)=x;module⟩

theorem mem_packCell_interior_iff (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (p x : Point (n+1)) :
    x∈interior (packCell W lam S p)↔x-secondMap W lam p∈interior (secondBody W lam S) := by
  let f := Homeomorph.addRight (secondMap W lam p)
  have he : packCell W lam S p=f '' secondBody W lam S := by
    ext x;constructor
    · rintro ⟨u,hu,y,hy,rfl⟩
      have heu := mem_singleton_iff.mp hu;subst u
      exact ⟨y,hy,by change y+secondMap W lam p=secondMap W lam p+y;abel⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨secondMap W lam p,mem_singleton _,y,hy,by change secondMap W lam p+y=y+secondMap W lam p;abel⟩
  rw [he,←f.image_interior]
  constructor
  · rintro ⟨y,hy,rfl⟩
    change y+secondMap W lam p-secondMap W lam p∈interior (secondBody W lam S)
    rwa [add_sub_cancel_right]
  · intro h
    exact ⟨x-secondMap W lam p,h,by change x-secondMap W lam p+secondMap W lam p=x;module⟩

end AcuteSets
