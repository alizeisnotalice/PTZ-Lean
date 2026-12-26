import AcuteSets.DirectionalArea

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n m : ℕ}

/-- Actual translation symmetry of the overlap volume: translate the
two intersection factors by the negative displacement. -/
theorem overlapBody_reverse_volume {C : Set (Point (n+1))} (v : Point (n+1)) (t : ℝ) :
    volume (overlapBody C v t)=volume (overlapBody C (-v) t) := by
  have he : ({-(t • v)}:Set (Point (n+1)))+overlapBody C v t=overlapBody C (-v) t := by
    ext x;constructor
    · rintro ⟨u,hu,y,⟨hy,⟨w,hw,z,hz,he⟩⟩,rfl⟩
      have hu' := mem_singleton_iff.mp hu
      have hw' := mem_singleton_iff.mp hw
      subst u;subst w
      refine ⟨?_,t • (-v),mem_singleton _,y,hy,by simp⟩
      change -(t • v)+y∈C
      have h : -(t • v)+y=z := by rw [←he];module
      rwa [h]
    · rintro ⟨hx,u,hu,y,hy,he⟩
      have hu' := mem_singleton_iff.mp hu;subst u
      refine ⟨-(t • v),mem_singleton _,y,⟨hy,?_⟩,?_⟩
      · refine ⟨t • v,mem_singleton _,x,hx,?_⟩
        rw [←he]
        change t • v+(t • (-v)+y)=y
        module
      · rw [←he];simp
  rw [←he,volume_translate]

theorem directionalLoss_reverse {C : Set (Point (n+1))} (v : Point (n+1)) (t : ℝ) :
    directionalLoss C v t=directionalLoss C (-v) t := by
  unfold directionalLoss
  rw [measureReal_def (s:=overlapBody C v t),overlapBody_reverse_volume,←measureReal_def]

/-- Actual normalized half-surface projection speed, i.e. σ(v) in the
manuscript, using true facet area and every unit normal. -/
def surfaceSpeed (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (v : Point (n+1)) : ℝ :=
  (∑ i,|⟪N i,v⟫_ℝ| *volume.real (facetBase N b i (B i)))/(2*volume.real (halfspaceBody N b))

theorem surfaceSpeed_nonneg (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (v : Point (n+1)) :
    0≤surfaceSpeed N b B v := by unfold surfaceSpeed; positivity

theorem surfaceSpeed_continuous (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    Continuous (surfaceSpeed N b B) := by
  unfold surfaceSpeed
  exact (continuous_finset_sum _ (fun i _=>(continuous_const.inner continuous_id).abs.mul continuous_const)).div_const _

/-- True directional loss is bounded by tσ(v), including zero
direction and extreme angles. Both signs enter via actual translation
symmetry, no assumed projection-area identity. -/
theorem directionalLoss_surfaceSpeed (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hb : ∀ i,0<b i) (hp : Function.Injective (fun i=>(N i,b i)))
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (v : Point (n+1)) {t : ℝ} (ht : 0≤t) :
    directionalLoss (halfspaceBody N b) v t≤t*surfaceSpeed N b B v := by
  let C := halfspaceBody N b
  let L := volume.real (C\shiftedBody C v t)
  have h1 := one_sided_directional_area N b hN hb hp hC B hB v ht
  have h2 := one_sided_directional_area N b hN hb hp hC B hB (-v) ht
  have hsym : volume.real (C\shiftedBody C v t)=volume.real (C\shiftedBody C (-v) t) := by
    have h := directionalLoss_reverse (C:=C) v t
    rw [directionalLoss_literal hC hpos,directionalLoss_literal hC hpos] at h
    exact (div_left_inj' hpos.ne').mp h
  rw [←hsym] at h2
  simp only [inner_neg_right,neg_neg] at h2
  have hsum : (∑ i,max (-⟪N i,v⟫_ℝ) 0*volume.real (facetBase N b i (B i)))+
      (∑ i,max ⟪N i,v⟫_ℝ 0*volume.real (facetBase N b i (B i)))=
      ∑ i,|⟪N i,v⟫_ℝ| *volume.real (facetBase N b i (B i)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←add_mul]
    congr 1
    rcases le_total 0 ⟪N i,v⟫_ℝ with h|h
    · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,zero_add,abs_of_nonneg h]
    · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,add_zero,abs_of_nonpos h]
  rw [directionalLoss_literal hC hpos,surfaceSpeed]
  apply (div_le_iff₀ hpos).mpr
  have hh := add_le_add h1 h2
  rw [←mul_add,hsum] at hh
  have he : t*((∑ i,|⟪N i,v⟫_ℝ| *volume.real (facetBase N b i (B i)))/(2*volume.real C))*volume.real C=
      t*(∑ i,|⟪N i,v⟫_ℝ| *volume.real (facetBase N b i (B i)))/2 := by field_simp [hpos.ne'] <;> ring
  rw [he]
  linarith

end AcuteSets
