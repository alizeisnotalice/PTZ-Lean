import AcuteSets.DirectionalPrism

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n m : ℕ}

theorem closedFacetBase_compact (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    IsCompact (closedFacetBase N b i B) := by
  apply (facetBase_compact_container N b hC B).of_isClosed_subset
  · exact (halfspaceBody_isClosed N b).preimage (facetPoint_continuous B _)
  · intro z hz
    refine ⟨facetPoint B (b i) z,hz,?_⟩
    change Fin.tail (basisCoords B (facetPoint B (b i) z))=z
    rw [facetPoint,(basisCoords B).apply_symm_apply]
    rfl

/-- One oblique prism has at most its genuine closed-facet area times
its normal-coordinate thickness, via the unit Jacobian and exact
translation invariance on every tangential section. -/
theorem entryPrism_volume (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (v : Point (n+1))
    (hC : IsCompact (halfspaceBody N b)) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) {t : ℝ} (ht : 0≤t) :
    volume.real (entryPrism N b v t i)≤t*max (-⟪N i,v⟫_ℝ) 0*volume.real (closedFacetBase N b i B) := by
  let k := -⟪N i,v⟫_ℝ
  let F := closedFacetBase N b i B
  by_cases hk : 0<k
  · have hP := entryPrism_compact N b v hC t i
    have hF := closedFacetBase_compact N b hC i B
    let A := facetNormalMap B (b i) ⁻¹' entryPrism N b v t i
    have hpres := facetNormalMap_preserving B (b i)
    have hA : MeasurableSet A := hP.measurableSet.preimage hpres.measurable
    have hvol := hpres.measure_preimage hP.measurableSet.nullMeasurableSet
    change ((volume : Measure ℝ).prod (volume : Measure (R193.Actual.RealCoords n))) A=volume (entryPrism N b v t i) at hvol
    rw [Measure.prod_apply hA] at hvol
    have hf (u : ℝ) :
        volume ((fun z : R193.Actual.RealCoords n=>(u,z)) ⁻¹' A)≤
          (Icc 0 (t*k)).indicator (fun _=>volume F) u := by
      have hs {z : R193.Actual.RealCoords n} (hz : (u,z)∈A) :
          u∈Icc 0 (t*k) ∧ z∈({(u/k) • Fin.tail (basisCoords B v)}:Set _)+F := by
        change facetNormalMap B (b i) (u,z)∈entryPrism N b v t i at hz
        rw [entryPrism,if_pos hk] at hz
        obtain ⟨y,⟨hy,hyplane⟩,w,⟨r,hr,rfl⟩,he⟩ := hz
        change y+r • v=facetNormalMap B (b i) (u,z) at he
        have hu : u=r*k := by
          have hh := facetNormalMap_slack B (b i) u z
          rw [hB,←he,inner_add_right,real_inner_smul_right,hyplane] at hh
          calc
            u=b i-(b i+r*⟪N i,v⟫_ℝ) := hh.symm
            _=r*k := by dsimp only [k];ring
        refine ⟨⟨by rw [hu];exact mul_nonneg hr.1 hk.le,by rw [hu];exact mul_le_mul_of_nonneg_right hr.2 hk.le⟩,?_⟩
        let z0 := Fin.tail (basisCoords B y)
        have hyz : facetPoint B (b i) z0=y := by
          unfold facetPoint z0
          have he0 : b i=basisCoords B y 0 := by rw [basisCoords_first,hB,hyplane]
          rw [he0]
          change (basisCoords B).symm (Fin.cons (basisCoords B y 0) (Fin.tail (basisCoords B y)))=y
          rw [Fin.cons_self_tail,(basisCoords B).symm_apply_apply]
        have hz0 : z0∈F := by change facetPoint B (b i) z0∈halfspaceBody N b; rwa [hyz]
        have hcoord := congrArg (fun x : Point (n+1)=>Fin.tail (basisCoords B x)) he
        change Fin.tail (basisCoords B (y+r • v))=Fin.tail (basisCoords B (facetNormalMap B (b i) (u,z))) at hcoord
        rw [map_add,map_smul,facetNormalMap,(basisCoords B).apply_symm_apply] at hcoord
        have heq : z0+r • Fin.tail (basisCoords B v)=z := hcoord
        refine ⟨(u/k) • Fin.tail (basisCoords B v),mem_singleton _,z0,hz0,?_⟩
        rw [hu,mul_div_cancel_right₀ _ hk.ne']
        change r • Fin.tail (basisCoords B v)+z0=z
        rw [add_comm]
        exact heq
      by_cases hu : u∈Icc 0 (t*k)
      · rw [indicator_of_mem hu,←coords_translate_volume ((u/k) • Fin.tail (basisCoords B v)) F]
        exact measure_mono fun z hz=>(hs hz).2
      · have he : (fun z : R193.Actual.RealCoords n=>(u,z)) ⁻¹' A=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact hu (hs hz).1
        rw [he,measure_empty,indicator_of_notMem hu]
    have hh := lintegral_mono (μ:=(volume : Measure ℝ)) hf
    rw [hvol,lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,Real.volume_Icc,sub_zero,mul_comm] at hh
    have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.measure_ne_top) hh
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg ht hk.le)] at hR
    change volume.real (entryPrism N b v t i)≤t*k*volume.real F at hR
    rw [max_eq_left hk.le]
    exact hR
  · rw [entryPrism,if_neg hk,measureReal_empty,max_eq_right (le_of_not_gt hk),mul_zero,zero_mul]

theorem one_sided_directional_area (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hb : ∀ i,0<b i) (hp : Function.Injective (fun i=>(N i,b i)))
    (hC : IsCompact (halfspaceBody N b)) (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (hB : ∀ i,B i 0=N i) (v : Point (n+1)) {t : ℝ} (ht : 0≤t) :
    volume.real (halfspaceBody N b\shiftedBody (halfspaceBody N b) v t)≤
      t*∑ i,max (-⟪N i,v⟫_ℝ) 0*volume.real (facetBase N b i (B i)) := by
  have hU : IsCompact (⋃ i,entryPrism N b v t i) := isCompact_iUnion fun i=>entryPrism_compact N b v hC t i
  refine (measureReal_mono (directionalLoss_cover N b v ht) hU.measure_ne_top).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := entryPrism_volume N b v hC i (B i) (hB i) ht
  have he := measure_congr (closedFacetBase_ae_eq N b hN hb hp i (B i) (hB i))
  change volume (closedFacetBase N b i (B i))=volume (facetBase N b i (B i)) at he
  rw [measureReal_def (s:=closedFacetBase N b i (B i)),he,←measureReal_def] at hh
  rw [←mul_assoc]
  exact hh

end AcuteSets
