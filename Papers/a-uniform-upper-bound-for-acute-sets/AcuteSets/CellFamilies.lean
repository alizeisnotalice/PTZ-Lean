import AcuteSets.HalfBodyMoments

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

theorem transformed_parentCell (W : Point (n+1) ≃L[ℝ] Point (n+1)) (p : Point (n+1)) :
    W '' parentCell S p=halfCell (W '' differenceBody S) (W p) := by
  ext x; constructor
  · rintro ⟨y,⟨u,⟨a,ha,b,hb,rfl⟩,rfl⟩,rfl⟩
    have he := mem_singleton_iff.mp ha; subst a
    rw [map_smul,map_add]
    exact smul_mem_smul_set (add_mem_add (mem_singleton _) (mem_image_of_mem _ hb))
  · rintro ⟨u,⟨a,ha,b,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    have he := mem_singleton_iff.mp ha; subst a
    refine ⟨(1/2:ℝ) • (p+z),smul_mem_smul_set (add_mem_add (mem_singleton _) hz),?_⟩
    rw [map_smul,map_add]

theorem halfCell_subset {C D : Set (Point (n+1))} (h : C⊆D) (p : Point (n+1)) : halfCell C p⊆halfCell D p := by
  simp only [halfCell_image]
  exact image_subset _ h

theorem transformed_outer_diff (W : Point (n+1) ≃L[ℝ] Point (n+1)) :
    (W '' outerBody S)-(W '' outerBody S)=(2:ℝ) • (W '' differenceBody S) := by
  have h1 : W '' (outerBody S-outerBody S)=(W '' outerBody S)-(W '' outerBody S) := by
    ext x; constructor
    · rintro ⟨z,⟨p,hp,q,hq,rfl⟩,rfl⟩
      rw [map_sub]; exact sub_mem_sub (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
    · rintro ⟨x,⟨p,hp,rfl⟩,y,⟨q,hq,rfl⟩,rfl⟩
      exact ⟨p-q,sub_mem_sub hp hq,map_sub W _ _⟩
  have h2 : W '' ((2:ℝ) • differenceBody S)=(2:ℝ) • (W '' differenceBody S) := by
    ext x; constructor
    · rintro ⟨z,⟨p,hp,rfl⟩,rfl⟩
      rw [map_smul]; exact smul_mem_smul_set (mem_image_of_mem _ hp)
    · rintro ⟨z,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨(2:ℝ) • p,smul_mem_smul_set hp,map_smul W _ _⟩
  rw [B_difference] at h1
  exact h1.symm.trans h2

theorem transformed_outer_volume_le (W : Point (n+1) ≃L[ℝ] Point (n+1)) :
    volume.real (W '' outerBody S)≤volume.real (W '' differenceBody S) := by
  rw [measureReal_def,measureReal_def,Measure.addHaar_image_continuousLinearEquiv volume W,
    Measure.addHaar_image_continuousLinearEquiv volume W]
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (D_compact (S:=S)).measure_ne_top B_volume_le_D) ENNReal.toReal_nonneg

theorem transformed_cell_inter_null (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) {p q : Point (n+1)}
    (hp : p∈S) (hq : q∈S) (hn : p≠q) :
    volume (halfCell (W '' differenceBody S) (W p)∩halfCell (W '' differenceBody S) (W q))=0 := by
  rw [←transformed_parentCell,←transformed_parentCell]
  let P := W '' parentCell S p
  let Q := W '' parentCell S q
  have hPc : Convex ℝ P := (cell_convex (S:=S) p).linear_image W.toLinearMap
  have hQc : Convex ℝ Q := (cell_convex (S:=S) q).linear_image W.toLinearMap
  have hd0 := parentCell_interiors_disjoint hS hp hq hn
  have hd : Disjoint (interior P) (interior Q) := by
    change Disjoint (interior (W.toHomeomorph '' parentCell S p)) (interior (W.toHomeomorph '' parentCell S q))
    rw [←W.toHomeomorph.image_interior,←W.toHomeomorph.image_interior]
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact Set.disjoint_left.mp hd0 hu (W.toHomeomorph.injective he ▸ hv)
  apply measure_mono_null (t:= frontier P∪frontier Q)
  · rintro x ⟨hx,hy⟩
    by_cases hxi : x∈interior P
    · have hyn : x∉interior Q := fun h=>Set.disjoint_left.mp hd hxi h
      exact Or.inr ⟨subset_closure hy,hyn⟩
    · exact Or.inl ⟨subset_closure hx,hxi⟩
  · exact measure_union_null (hPc.addHaar_frontier volume) (hQc.addHaar_frontier volume)

/-- Genuine union of full or half cells at any actual finite subset. -/
def cellFamily (W : Point (n+1) ≃L[ℝ] Point (n+1)) (C : Set (Point (n+1)))
    (H : Finset (Point (n+1))) : Set (Point (n+1)) := ⋃ p : ↥H, halfCell C (W p)

theorem cellFamily_compact (W : Point (n+1) ≃L[ℝ] Point (n+1)) {C : Set (Point (n+1))}
    (hC : IsCompact C) (H : Finset (Point (n+1))) : IsCompact (cellFamily W C H) :=
  isCompact_iUnion fun p=>halfCell_compact hC (W p)

theorem cellFamily_subset_outer (W : Point (n+1) ≃L[ℝ] Point (n+1)) {C : Set (Point (n+1))}
    (hC : C⊆W '' differenceBody S) {H : Finset (Point (n+1))} (hH : H⊆S) :
    cellFamily W C H⊆W '' outerBody S := by
  apply iUnion_subset
  intro p
  apply (halfCell_subset hC (W p)).trans
  rw [←transformed_parentCell]
  exact image_subset _ (cell_subset_B (hH p.property))

theorem cellFamily_pairwise (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) {C : Set (Point (n+1))}
    (hC : C⊆W '' differenceBody S) {H : Finset (Point (n+1))} (hH : H⊆S) :
    Pairwise (fun p q : ↥H=>AEDisjoint volume (halfCell C (W p)) (halfCell C (W q))) := by
  intro p q hpq
  exact measure_mono_null (inter_subset_inter (halfCell_subset hC _) (halfCell_subset hC _))
    (transformed_cell_inter_null W hS (hH p.property) (hH q.property) (fun h=>hpq (Subtype.ext h)))

/-- Actual family volume is the exact sum of its cell volumes; closed
cell boundaries remain null, including arbitrary half-cells. -/
theorem cellFamily_volume (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) {C : Set (Point (n+1))}
    (hC : IsCompact C) (hsub : C⊆W '' differenceBody S) {H : Finset (Point (n+1))} (hH : H⊆S) :
    volume.real (cellFamily W C H)=((1/2:ℝ)^(n+1))*H.card*volume.real C := by
  classical
  let f : ↥H→Set (Point (n+1)) := fun p=>halfCell C (W p)
  have h := measureReal_biUnion_finset₀ (μ:=(volume:Measure (Point (n+1)))) (s:=Finset.univ) (f:=f)
    (fun i _ j _ hij=>cellFamily_pairwise W hS hsub hH hij)
    (fun i _=>(halfCell_compact hC (W i)).measurableSet.nullMeasurableSet)
    (fun i _=>(halfCell_compact hC (W i)).measure_ne_top)
  have he : (⋃ b∈(Finset.univ : Finset ↥H),f b)=cellFamily W C H := by simp [cellFamily,f]
  rw [he] at h
  change volume.real (cellFamily W C H) = ∑ p : ↥H,volume.real (halfCell C (W p)) at h
  rw [h]
  simp_rw [halfCell_volume]
  simp [mul_assoc,mul_comm,mul_left_comm]

theorem cellFamily_integral (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) {C : Set (Point (n+1))}
    (hC : IsCompact C) (hsub : C⊆W '' differenceBody S) {H : Finset (Point (n+1))} (hH : H⊆S)
    (f : Point (n+1)→ℝ) (hf : Continuous f) :
    (∫ x in cellFamily W C H,f x)=∑ p∈H,∫ x in halfCell C (W p),f x := by
  classical
  have hi : IntegrableOn f (cellFamily W C H) volume := hf.continuousOn.integrableOn_compact (cellFamily_compact W hC H)
  unfold cellFamily at hi ⊢
  rw [integral_iUnion_ae (fun p : ↥H=>(halfCell_compact hC (W p)).measurableSet.nullMeasurableSet)
    (cellFamily_pairwise W hS hsub hH) hi,tsum_fintype,Finset.univ_eq_attach]
  exact Finset.sum_attach H (fun p=>∫ x in halfCell C (W p),f x)

/-- Different actual vertex subfamilies give pairwise-null true closed
cell unions. -/
theorem cellFamilies_disjoint_ae (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) {C D : Set (Point (n+1))}
    (hC : C⊆W '' differenceBody S) (hD : D⊆W '' differenceBody S)
    {H G : Finset (Point (n+1))} (hH : H⊆S) (hG : G⊆S) (hd : Disjoint H G) :
    AEDisjoint volume (cellFamily W C H) (cellFamily W D G) := by
  apply measure_mono_null (t:= ⋃ p : ↥H, ⋃ q : ↥G,
    halfCell (W '' differenceBody S) (W p)∩halfCell (W '' differenceBody S) (W q))
  · rintro x ⟨hx,hy⟩
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨q,halfCell_subset hC _ hp,halfCell_subset hD _ hq⟩⟩
  · rw [measure_iUnion_null_iff]
    intro p
    rw [measure_iUnion_null_iff]
    intro q
    apply transformed_cell_inter_null W hS (hH p.property) (hG q.property)
    intro he
    exact Finset.disjoint_left.mp hd p.property (he ▸ q.property)

/-- Exact first moment of the finite real cell family. -/
theorem cellFamily_first (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) {C : Set (Point (n+1))}
    (hC : IsCompact C) (hpos : 0<volume.real C) (hsub : C⊆W '' differenceBody S)
    {H : Finset (Point (n+1))} (hH : H⊆S) (a : Point (n+1)) :
    (∫ x in cellFamily W C H,⟪a,x⟫_ℝ)=
    ((1/2:ℝ)^(n+1))*volume.real C/2*((∑ p∈H,⟪a,W p⟫_ℝ)+H.card*(∫ x,⟪a,x⟫_ℝ ∂normalizedBody C)) := by
  rw [cellFamily_integral W hS hC hsub hH (fun x : Point (n+1)=>⟪a,x⟫_ℝ) (continuous_const.inner continuous_id)]
  simp_rw [halfCell_first hC hpos]
  have he (p : Point (n+1)) : ((1/2:ℝ)^(n+1))*volume.real C*((⟪a,W p⟫_ℝ+(∫ x,⟪a,x⟫_ℝ ∂normalizedBody C))/2) =
      ((1/2:ℝ)^(n+1))*volume.real C/2*(⟪a,W p⟫_ℝ+(∫ x,⟪a,x⟫_ℝ ∂normalizedBody C)) := by ring
  simp_rw [he]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]

end AcuteSets
