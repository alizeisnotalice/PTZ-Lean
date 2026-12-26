import AcuteSets.FacetErosion

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n m : ℕ} {S : Finset (Point (n+1))}

theorem halfspaceBody_scale (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    {r : ℝ} (hr : 0<r) : halfspaceBody N (fun i=>r*b i)=r • halfspaceBody N b := by
  ext x;constructor
  · intro hx
    refine ⟨r⁻¹ • x,?_,?_⟩
    · intro i
      have hh := hx i
      change ⟪N i,r⁻¹ • x⟫_ℝ≤b i
      rw [real_inner_smul_right,←div_eq_inv_mul]
      exact (div_le_iff₀ hr).mpr (by rwa [mul_comm])
    · change r • (r⁻¹ • x)=x
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  · rintro ⟨y,hy,rfl⟩ i
    change ⟪N i,r • y⟫_ℝ≤r*b i
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hy i) hr.le

theorem openFacet_scale (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    {r : ℝ} (hr : 0<r) : openFacet N (fun j=>r*b j) i=r • openFacet N b i := by
  ext x;constructor
  · intro hx
    refine ⟨r⁻¹ • x,?_,?_⟩
    · refine ⟨?_,?_⟩
      · change ⟪N i,r⁻¹ • x⟫_ℝ=b i
        rw [real_inner_smul_right,hx.1,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
      · intro j hj
        change ⟪N j,r⁻¹ • x⟫_ℝ<b j
        rw [real_inner_smul_right,←div_eq_inv_mul]
        exact (div_lt_iff₀ hr).mpr (by rw [mul_comm];exact hx.2 j hj)
    · change r • (r⁻¹ • x)=x
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,?_⟩
    · change ⟪N i,r • y⟫_ℝ=r*b i
      rw [real_inner_smul_right,hy.1]
    · intro j hj
      change ⟪N j,r • y⟫_ℝ<r*b j
      rw [real_inner_smul_right]
      exact mul_lt_mul_of_pos_left (hy.2 j hj) hr

theorem facetPoint_scale (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h r : ℝ)
    (z : R193.Actual.RealCoords n) : facetPoint B (r*h) (r • z)=r • facetPoint B h z := by
  apply (basisCoords B).injective
  rw [facetPoint,facetPoint,map_smul,(basisCoords B).apply_symm_apply,(basisCoords B).apply_symm_apply]
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [realCons]

theorem facetBase_scale (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) {r : ℝ} (hr : 0<r) :
    facetBase N (fun j=>r*b j) i B=r • facetBase N b i B := by
  ext z;constructor
  · intro hz
    refine ⟨r⁻¹ • z,?_,by change r • (r⁻¹ • z)=z; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]⟩
    have he : facetPoint B (r*b i) z=r • facetPoint B (b i) (r⁻¹ • z) := by
      rw [←facetPoint_scale,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    change facetPoint B (r*b i) z∈openFacet N (fun j=>r*b j) i at hz
    rw [he,openFacet_scale N b i hr] at hz
    obtain ⟨y,hy,he'⟩ := hz
    have hh := congrArg (fun x : Point (n+1)=>r⁻¹ • x) he'
    change r⁻¹ • (r • y)=r⁻¹ • (r • facetPoint B (b i) (r⁻¹ • z)) at hh
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at hh
    change facetPoint B (b i) (r⁻¹ • z)∈openFacet N b i
    rwa [←hh]
  · rintro ⟨z,hz,rfl⟩
    change facetPoint B (r*b i) (r • z)∈openFacet N (fun j=>r*b j) i
    rw [facetPoint_scale,openFacet_scale N b i hr]
    exact smul_mem_smul_set hz

theorem facetArea_scale (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) {r : ℝ} (hr : 0<r) :
    facetArea N (fun i=>r*b i) B=r^n*facetArea N b B := by
  unfold facetArea
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [facetBase_scale N b i (B i) hr,measureReal_def,Measure.addHaar_smul_of_nonneg _ hr.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←measureReal_def]
  congr 1
  simp [R193.Actual.RealCoords,Module.finrank_pi]

theorem halfspaceBody_volume_scale (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) {r : ℝ} (hr : 0<r) :
    volume.real (halfspaceBody N (fun i=>r*b i))=r^(n+1)*volume.real (halfspaceBody N b) := by
  rw [halfspaceBody_scale N b hr,measureReal_def,Measure.addHaar_smul_of_nonneg _ hr.le,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←measureReal_def]

/-- The actual facet area sum is strictly positive for a full-dimensional
compact body: if every true facet has zero area, the verified normal
coordinate erosion formula forces zero ambient volume. -/
theorem facetArea_pos (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (hp : Function.Injective (fun i=>(N i,b i))) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i) :
    0<facetArea N b B := by
  by_contra! h
  have hs : facetArea N b B=0 := le_antisymm h (Finset.sum_nonneg fun _ _=>measureReal_nonneg)
  have hi (i : Fin (m+1)) : volume (facetBase N b i (B i))=0 := by
    have hh : volume.real (facetBase N b i (B i))≤facetArea N b B := Finset.single_le_sum (f:=fun j=>volume.real (facetBase N b j (B j))) (fun j _=>measureReal_nonneg) (Finset.mem_univ i)
    rw [hs] at hh
    have he : volume.real (facetBase N b i (B i))=0 := le_antisymm hh measureReal_nonneg
    rw [measureReal_def,ENNReal.toReal_eq_zero_iff] at he
    exact he.resolve_right (facetBase_finite N b hC i (B i))
  have hvol := erosion_facet_sum N b hN hC hp hne B hB (v:=0) le_rfl
  have he : erodedBody N b 0=halfspaceBody N b := by ext x; simp [erodedBody,halfspaceBody]
  rw [he] at hvol
  have hsum : (∑ i,∫ z in facetBase N b i (B i),max (facetRadius N b i (hne i) (B i) z-0) 0)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Measure.restrict_eq_zero.mpr (hi i),integral_zero_measure]
  rw [hsum] at hvol
  linarith

theorem secondBody_scale (W : Point (n+1) ≃L[ℝ] Point (n+1)) (r : ℝ) :
    secondBody W r S=r • secondBody W 1 S := by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨secondMap W 1 y,mem_image_of_mem _ hy,?_⟩
    simp [secondMap]
  · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨z,hz,?_⟩
    simp [secondMap]

/-- Construct the second coordinate scale λ>0 with actual facet area
exactly equal to true ambient volume. There is no free normalization
constant or assumed surface-to-volume ratio. -/
theorem exists_area_normalized_secondBody (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hfull : (interior (hull S)).Nonempty) :
    ∃ r : ℝ, 0<r ∧ ∃ m : ℕ, ∃ N : Fin (m+1)→Point (n+1), ∃ b : Fin (m+1)→ℝ,
      ∃ B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)),
      (∀ i,‖N i‖=1) ∧ (∀ i,B i 0=N i) ∧ Function.Injective (fun i=>(N i,b i)) ∧
      secondBody W r S=halfspaceBody N b ∧ 0<volume.real (halfspaceBody N b) ∧
      facetArea N b B=volume.real (halfspaceBody N b) := by
  obtain ⟨m,N,b,hN,hp,hC⟩ := secondBody_unit_halfspaces (S:=S) W zero_lt_one hfull
  have hc : IsCompact (halfspaceBody N b) := hC ▸ secondBody_compact W 1
  obtain ⟨e,he,hball⟩ := secondBody_center_ball W zero_lt_one hfull
  rw [hC] at hball
  have hne : (halfspaceBody N b).Nonempty := ⟨0,hball (mem_ball_self he)⟩
  have hpos : 0<volume.real (halfspaceBody N b) := ENNReal.toReal_pos
    ((isOpen_ball.measure_pos volume ⟨0,mem_ball_self he⟩).trans_le (measure_mono hball)).ne' hc.measure_ne_top
  have hn (i : Fin (m+1)) := positiveCoeffs_nonempty N b hN hc hne i
  choose B hB using fun i=>exists_directional_basis (hN i)
  have hA := facetArea_pos N b hN hc hpos hp hn B hB
  let r := facetArea N b B/volume.real (halfspaceBody N b)
  have hr : 0<r := div_pos hA hpos
  refine ⟨r,hr,m,N,(fun i=>r*b i),B,hN,hB,?_,?_,?_,?_⟩
  · intro i j h
    change (N i,r*b i)=(N j,r*b j) at h
    have h1 : N i=N j := congrArg (fun p : Point (n+1)×ℝ=>p.1) h
    have h2 : r*b i=r*b j := congrArg (fun p : Point (n+1)×ℝ=>p.2) h
    apply hp
    change (N i,b i)=(N j,b j)
    exact Prod.ext h1 (mul_left_cancel₀ hr.ne' h2)
  · rw [halfspaceBody_scale N b hr,secondBody_scale,hC]
  · rw [halfspaceBody_volume_scale N b hr]; positivity
  · rw [facetArea_scale N b B hr,halfspaceBody_volume_scale N b hr,pow_succ]
    have h : r*volume.real (halfspaceBody N b)=facetArea N b B := by dsimp [r];field_simp [hpos.ne']
    rw [mul_assoc,h]

end AcuteSets
