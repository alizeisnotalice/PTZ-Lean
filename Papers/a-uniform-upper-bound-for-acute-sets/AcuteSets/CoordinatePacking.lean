import AcuteSets.SlicePacking
import AcuteSets.FullSpanReduction

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

abbrev PackedCoords (n : ℕ) := R193.Actual.RealCoords (n+1)

theorem coordCell_eq (T : Point (n+1) ≃L[ℝ] PackedCoords n) (p : Point (n+1)) :
    T '' parentCell S p=productCell (T '' differenceBody S) (T p) := by
  ext x; constructor
  · rintro ⟨y,⟨u,⟨a,ha,b,hb,rfl⟩,rfl⟩,rfl⟩
    have he := mem_singleton_iff.mp ha; subst a
    rw [map_smul,map_add]
    exact smul_mem_smul_set (add_mem_add (mem_singleton _) (mem_image_of_mem _ hb))
  · rintro ⟨u,⟨a,ha,b,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    have he := mem_singleton_iff.mp ha; subst a
    refine ⟨(1/2:ℝ) • (p+z),smul_mem_smul_set (add_mem_add (mem_singleton _) hz),?_⟩
    rw [map_smul,map_add]

theorem coord_outer_diff (T : Point (n+1) ≃L[ℝ] PackedCoords n) :
    (T '' outerBody S)-(T '' outerBody S)=(2:ℝ) • (T '' differenceBody S) := by
  have h1 : T '' (outerBody S-outerBody S)=(T '' outerBody S)-(T '' outerBody S) := by
    ext x; constructor
    · rintro ⟨z,⟨p,hp,q,hq,rfl⟩,rfl⟩
      rw [map_sub]; exact sub_mem_sub (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
    · rintro ⟨x,⟨p,hp,rfl⟩,y,⟨q,hq,rfl⟩,rfl⟩
      exact ⟨p-q,sub_mem_sub hp hq,map_sub T _ _⟩
  have h2 : T '' ((2:ℝ) • differenceBody S)=(2:ℝ) • (T '' differenceBody S) := by
    ext x; constructor
    · rintro ⟨z,⟨p,hp,rfl⟩,rfl⟩
      rw [map_smul]; exact smul_mem_smul_set (mem_image_of_mem _ hp)
    · rintro ⟨z,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨(2:ℝ) • p,smul_mem_smul_set hp,map_smul T _ _⟩
  rw [B_difference] at h1
  exact h1.symm.trans h2

/-- Distinct transformed closed cells intersect in a Haar-null set:
ordinary interiors are genuinely disjoint and convex boundaries null. -/
theorem coordCell_inter_null (T : Point (n+1) ≃L[ℝ] PackedCoords n)
    (hS : IsAcute (S:Set (Point (n+1)))) {p q : Point (n+1)}
    (hp : p∈S) (hq : q∈S) (hn : p≠q) :
    volume ((T '' parentCell S p)∩(T '' parentCell S q))=0 := by
  let P := T '' parentCell S p
  let Q := T '' parentCell S q
  have hP : IsCompact P := (cell_compact (S:=S) p).image T.continuous
  have hQ : IsCompact Q := (cell_compact (S:=S) q).image T.continuous
  have hPc : Convex ℝ P := (cell_convex (S:=S) p).linear_image T.toLinearMap
  have hQc : Convex ℝ Q := (cell_convex (S:=S) q).linear_image T.toLinearMap
  have hd0 := parentCell_interiors_disjoint hS hp hq hn
  have hd : Disjoint (interior P) (interior Q) := by
    change Disjoint (interior (T.toHomeomorph '' parentCell S p)) (interior (T.toHomeomorph '' parentCell S q))
    rw [←T.toHomeomorph.image_interior,←T.toHomeomorph.image_interior]
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact Set.disjoint_left.mp hd0 hu (T.toHomeomorph.injective he ▸ hv)
  apply measure_mono_null (t:= frontier P∪frontier Q)
  · rintro x ⟨hx,hy⟩
    by_cases hxi : x∈interior P
    · have hyn : x∉interior Q := fun h=>Set.disjoint_left.mp hd hxi h
      exact Or.inr ⟨subset_closure hy,hyn⟩
    · exact Or.inl ⟨subset_closure hx,hxi⟩
  · exact measure_union_null (hPc.addHaar_frontier volume) (hQc.addHaar_frontier volume)

/-- The transformed D body has genuine positive volume after any invertible
linear coordinate change of a full-dimensional original hull. -/
theorem coordDifference_positive (T : Point (n+1) ≃L[ℝ] PackedCoords n)
    (hfull : (interior (hull S)).Nonempty) : 0<volume.real (T '' differenceBody S) := by
  obtain ⟨r,hr,hs⟩ := D_contains_ball hfull
  have hO := T.isOpenMap _ (isOpen_ball : IsOpen (ball (0:Point (n+1)) r))
  have hne : (T '' ball (0:Point (n+1)) r).Nonempty := ⟨T 0,⟨0,mem_ball_self hr,rfl⟩⟩
  have hpos := hO.measure_pos (volume : Measure (PackedCoords n)) hne
  have hsub := image_subset T hs
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono hsub)).ne'
    ((D_compact (S:=S)).image T.continuous).measure_ne_top

/-- Raw transformed slice volume estimate, before rescaling height and
normalizing. All vertices are actual points of the finite subset H. -/
theorem transformed_slice_raw_ae (T : Point (n+1) ≃L[ℝ] PackedCoords n)
    (hS : IsAcute (S:Set (Point (n+1)))) (H : Finset (Point (n+1))) (hH : H⊆S) :
    ∀ᵐ t ∂(volume : Measure ℝ), (∑ p : ↥H,volume.real (sectionAt (T '' parentCell S p) t))≤
      volume.real (sectionAt (T '' differenceBody S) 0) := by
  classical
  let B := T '' outerBody S
  let D := T '' differenceBody S
  let cells : ↥H → Set (PackedCoords n) := fun p=>T '' parentCell S p
  have hB : IsCompact B := (B_compact (S:=S)).image T.continuous
  have hD : IsCompact D := (D_compact (S:=S)).image T.continuous
  have hc (p : ↥H) : IsCompact (cells p) := (cell_compact (S:=S) p).image T.continuous
  have hsub (p : ↥H) : cells p⊆B := image_subset _ (cell_subset_B (hH p.property))
  have hpair : Pairwise fun p q : ↥H=>volume (cells p∩cells q)=0 := by
    intro p q hpq
    exact coordCell_inter_null T hS (hH p.property) (hH q.property) (fun h=>hpq (Subtype.ext h))
  have hAE := slice_cell_sum_ae cells hc hB hsub hpair
  have hbound (t : ℝ) : volume.real (sectionAt B t)≤volume.real (sectionAt D 0) :=
    (ENNReal.toReal_le_toReal (sectionAt_compact hB t).measure_ne_top
      (sectionAt_compact hD 0).measure_ne_top).mpr (central_slice_volume_bound hB hD (coord_outer_diff (S:=S) T) t)
  exact hAE.mono (fun t ht => ht.trans (hbound t))

/-- At the actual scaled height v/2, the sum is a fixed power of 1/2
times the genuine unnormalized section volumes. -/
theorem transformed_slice_scaled_ae (T : Point (n+1) ≃L[ℝ] PackedCoords n)
    (hS : IsAcute (S:Set (Point (n+1)))) (H : Finset (Point (n+1))) (hH : H⊆S) :
    ∀ᵐ v ∂(volume : Measure ℝ), ((1/2:ℝ)^n)*
      (∑ p∈H,volume.real (sectionAt (T '' differenceBody S) (v-T p 0)))≤
      volume.real (sectionAt (T '' differenceBody S) 0) := by
  classical
  let D := T '' differenceBody S
  have h0 := transformed_slice_raw_ae T hS H hH
  have hm : Measure.QuasiMeasurePreserving (fun v : ℝ => (1/2:ℝ) • v) volume volume :=
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (r:=1/2) (by norm_num)
  have hscale := hm.ae h0
  filter_upwards [hscale] with v hv
  change (∑ p : ↥H,volume.real (sectionAt (T '' parentCell S p) ((1/2:ℝ) • v)))≤volume.real (sectionAt D 0) at hv
  rw [show (1/2:ℝ) • v=v/2 by simp [smul_eq_mul]; ring] at hv
  have hcell (p : ↥H) : T '' parentCell S p=productCell D (T p) := coordCell_eq T p
  simp_rw [hcell,section_productCell_volume] at hv
  rw [←Finset.mul_sum,Finset.univ_eq_attach] at hv
  have he := Finset.sum_attach H (fun p : Point (n+1)=>volume.real (sectionAt D (v-T p 0)))
  rw [he] at hv
  exact hv

/-- Actual normalized packing on almost every coordinate section of the
true transformed D, retaining every actual vertex subset H. -/
theorem actual_slice_packing (T : Point (n+1) ≃L[ℝ] PackedCoords n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (H : Finset (Point (n+1))) (hH : H⊆S) :
    ∀ᵐ v ∂(volume : Measure ℝ),
    ((1/2:ℝ)^(n+1))*(∑ p∈H,sectionDensity (T '' differenceBody S) (v-T p 0)) ≤
      sectionDensity (T '' differenceBody S) 0/2 := by
  let D := T '' differenceBody S
  have hpos : 0<volume.real D := coordDifference_positive T hfull
  filter_upwards [transformed_slice_scaled_ae T hS H hH] with v hv
  change (1/2:ℝ)^n*(∑ p∈H,volume.real (sectionAt D (v-T p 0)))≤volume.real (sectionAt D 0) at hv
  change (1/2:ℝ)^(n+1)*(∑ p∈H,sectionDensity D (v-T p 0))≤sectionDensity D 0/2
  simp_rw [sectionDensity]
  rw [←Finset.mul_sum,pow_succ]
  have ht := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hpos.le)
  linarith only [show (1/2:ℝ)^n*2⁻¹*((volume.real D)⁻¹*(∑ p∈H,volume.real (sectionAt D (v-T p 0))))=(1/2)*((volume.real D)⁻¹*((1/2:ℝ)^n*(∑ p∈H,volume.real (sectionAt D (v-T p 0))))) by ring,
    ht]

end AcuteSets
