import AcuteSets.WidenedFacet

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace Pointwise ENNReal Topology BigOperators
variable {n m : ℕ}

def outerSlab (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (s : ℝ) (i : Fin (m+1)) :=
  widenedBody N b s∩{x | b i<⟪N i,x⟫_ℝ}

theorem outerSlab_measurable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (s : ℝ) (i : Fin (m+1)) :
    MeasurableSet (outerSlab N b s i) :=
  (halfspaceBody_isClosed N _).measurableSet.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

theorem outerSlab_preimage_subset (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) {s : ℝ} :
    facetNormalMap B (b i) ⁻¹' outerSlab N b s i⊆Ico (-s) 0 ×ˢ wideFacetBase N b i B (2*s) := by
  rintro ⟨u,z⟩ ⟨hx,hx'⟩
  let x := facetNormalMap B (b i) (u,z)
  let y := facetPoint B (b i) z
  have hsi : b i-⟪N i,x⟫_ℝ=u := by rw [←hB]; exact facetNormalMap_slack B (b i) u z
  have hxi : ⟪N i,x⟫_ℝ≤b i+s := hx i
  have hx'i : b i<⟪N i,x⟫_ℝ := hx'
  have hu : -s≤u := by linarith
  have hu0 : u<0 := by linarith
  refine ⟨⟨hu,hu0⟩,?_⟩
  have hy : y=x+u • N i := by
    dsimp [x,y]
    rw [facetNormalMap_eq,hB]
    module
  intro j
  change ⟪N j,y⟫_ℝ≤b j+2*s
  rw [hy,inner_add_right,real_inner_smul_right]
  have hinner := abs_real_inner_le_norm (N j) (N i)
  rw [hN j,hN i,mul_one] at hinner
  have hlow := (abs_le.mp hinner).1
  have hmul := mul_le_mul_of_nonpos_left hlow hu0.le
  have hxj : ⟪N j,x⟫_ℝ≤b j+s := hx j
  linarith

/-- Exterior slab bound in genuine Lebesgue measure using the unit
normal Jacobian and expanded facet areas. -/
theorem outerSlab_volume (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (i : Fin (m+1)) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) {s : ℝ} (hs : 0≤s) :
    volume.real (outerSlab N b s i)≤s*volume.real (wideFacetBase N b i B (2*s)) := by
  let F := wideFacetBase N b i B (2*s)
  have hF := wideFacetBase_compact N b hC hb i B (s:=2*s) (by positivity)
  have hpres := facetNormalMap_preserving B (b i)
  have hV := hpres.measure_preimage (outerSlab_measurable N b s i).nullMeasurableSet
  have hbound := measure_mono (μ:=(volume : Measure ℝ).prod (volume : Measure (R193.Actual.RealCoords n)))
    (outerSlab_preimage_subset N b hN i B hB (s:=s))
  rw [hV,Measure.prod_prod,Real.volume_Ico,zero_sub,neg_neg] at hbound
  have hfin : ENNReal.ofReal s*volume F≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.measure_ne_top
  have hR := ENNReal.toReal_mono hfin hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs] at hR
  exact hR

theorem body_subset_outerParallel (C : Set (Point (n+1))) (s : ℝ) :
    C⊆outerParallel C s := by
  intro x hx
  exact ⟨x,hx,0,⟨0,by simp,by simp⟩,by simp⟩

/-- An independent first-order upper bound for the actual exterior
parallel volume, requiring no Steiner polynomial/differentiability
premise. The expanded facet areas have already been proved to converge
to the true facet area. -/
theorem outer_layer_upper (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    {s : ℝ} (hs : 0≤s) :
    volume.real (outerParallel (halfspaceBody N b) s)-volume.real (halfspaceBody N b)≤
      s*∑ i,volume.real (wideFacetBase N b i (B i) (2*s)) := by
  let C := halfspaceBody N b
  let P := outerParallel C s
  let U := ⋃ i,outerSlab N b s i
  have hcover : P\C⊆U := by
    rintro x ⟨hx,hxC⟩
    have hxW := outerParallel_subset_widened N b hN hs hx
    have he : ¬∀ i,⟪N i,x⟫_ℝ≤b i := hxC
    push_neg at he
    obtain ⟨i,hi⟩ := he
    exact mem_iUnion.mpr ⟨i,hxW,hi⟩
  have hUW : U⊆widenedBody N b s := by
    intro x hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx; exact hi.1
  have hV := measureReal_mono (μ:=(volume : Measure (Point (n+1)))) hcover
    (measure_ne_top_of_subset hUW (widenedBody_compact N b hC hb hs).measure_ne_top)
  rw [measureReal_diff (body_subset_outerParallel C s) hC.measurableSet (outerParallel_compact hC s).measure_ne_top] at hV
  refine hV.trans ((measureReal_iUnion_fintype_le (μ:=(volume : Measure (Point (n+1)))) _).trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>outerSlab_volume N b hN hC hb i (B i) (hB i) hs

end AcuteSets
