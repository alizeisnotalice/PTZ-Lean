import AcuteSets.GaussianTail

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal
variable {n m : ℕ}

/-- On the outward normal ray of a genuine closed facet, its base point
is the unique nearest point of the actual polytope. -/
theorem outward_nearest (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (i : Fin (m+1))
    {y : Point (n+1)} (hy : y∈halfspaceBody N b) (hyplane : ⟪N i,y⟫_ℝ=b i)
    {s : ℝ} (hs : 0<s) :
    infDist (y+s • N i) (halfspaceBody N b)=s ∧
      ∀ z∈halfspaceBody N b,dist (y+s • N i) z≤s→z=y := by
  let x := y+s • N i
  have hdy : dist x y=s := by
    rw [dist_eq_norm,show x-y=s • N i by dsimp [x];module,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.le,hN i,mul_one]
  have hclose (z : Point (n+1)) (hz : z∈halfspaceBody N b) (hzd : dist x z≤s) : z=y := by
    have hsz : 0≤⟪N i,y-z⟫_ℝ := by
      rw [inner_sub_right,hyplane]
      exact sub_nonneg.mpr (hz i)
    have he : x-z=s • N i+(y-z) := by dsimp [x];module
    have hq := pow_le_pow_left₀ dist_nonneg hzd 2
    rw [dist_eq_norm,he,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.le,hN i,mul_one,real_inner_smul_left] at hq
    have hmul := mul_nonneg hs.le hsz
    have hh : ‖y-z‖^2=0 := by nlinarith [sq_nonneg ‖y-z‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))).symm
  refine ⟨?_,hclose⟩
  obtain ⟨z,hz,he⟩ := hC.exists_infDist_eq_dist ⟨y,hy⟩ x
  have hle := (infDist_le_dist_of_mem hy).trans_eq hdy
  have hzd : dist x z≤s := he ▸ hle
  rw [hclose z hz hzd,hdy] at he
  exact he

/-- Measurable genuine open-facet outward region, given by the exact
negative-slack normal coordinate. -/
def outwardRegion (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1)) : Set (Point (n+1)) :=
  {x | slack N b i x<0 ∧ x+slack N b i x • N i∈openFacet N b i}

theorem outwardRegion_measurable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1)) :
    MeasurableSet (outwardRegion N b i) := by
  have hs : Continuous (slack N b i) := continuous_const.sub (continuous_const.inner continuous_id)
  exact (isOpen_lt hs continuous_const).measurableSet.inter
    ((openFacet_measurable N b i).preimage (continuous_id.add (hs.smul continuous_const)).measurable)

theorem outwardRegion_subset_compl (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1)) :
    outwardRegion N b i⊆(halfspaceBody N b)ᶜ := by
  rintro x ⟨hx,_⟩ hxC
  exact not_lt_of_ge (sub_nonneg.mpr (hxC i)) hx

theorem outwardRegion_distance (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (i : Fin (m+1))
    {x : Point (n+1)} (hx : x∈outwardRegion N b i) :
    infDist x (halfspaceBody N b)= -slack N b i x ∧
      ∀ z∈halfspaceBody N b,dist x z≤ -slack N b i x→z=x+slack N b i x • N i := by
  let y := x+slack N b i x • N i
  let s := -slack N b i x
  have he : y+s • N i=x := by dsimp only [y,s];module
  have h := outward_nearest N b hN hC i (openFacet_subset_body N b i hx.2) hx.2.1 (s:=s) (neg_pos.mpr hx.1)
  rwa [he] at h

theorem outwardRegion_pairwise (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) :
    Pairwise (fun i j=>Disjoint (outwardRegion N b i) (outwardRegion N b j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  let y := x+slack N b i x • N i
  let z := x+slack N b j x • N j
  have hy : y∈openFacet N b i := hi.2
  have hz : z∈openFacet N b j := hj.2
  have hdi := outwardRegion_distance N b hN hC i hi
  have hdj := outwardRegion_distance N b hN hC j hj
  have hdist : dist x z= -slack N b j x := by
    rw [dist_eq_norm,show x-z=-(slack N b j x) • N j by dsimp [z];module,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (neg_nonneg.mpr hj.1.le),hN j,mul_one]
  have he : z=y := hdi.2 z (openFacet_subset_body N b j hz) (by rw [hdist,←hdj.1,hdi.1])
  have hstrict := hy.2 j (Ne.symm hij)
  rw [←he,hz.1] at hstrict
  exact lt_irrefl _ hstrict

/-- Genuine outward normal preimage with all positive distances, and
true planar area base. This is the Jacobian chart used in the exterior
subtraction term. -/
theorem facetNormal_outward_preimage (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (i : Fin (m+1)) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) :
    facetNormalMap B (b i) ⁻¹' outwardRegion N b i=Iio (0:ℝ)×ˢfacetBase N b i B := by
  ext p
  let x := facetNormalMap B (b i) p
  let y := facetPoint B (b i) p.2
  have hs : slack N b i x=p.1 := by
    unfold slack
    rw [←hB]
    exact facetNormalMap_slack B (b i) p.1 p.2
  have hy : x+p.1 • N i=y := by
    change facetNormalMap B (b i) (p.1,p.2)+p.1 • N i=facetPoint B (b i) p.2
    rw [facetNormalMap_eq,hB]
    module
  change (slack N b i x<0 ∧ x+slack N b i x • N i∈openFacet N b i)↔(p.1∈Iio 0 ∧ y∈openFacet N b i)
  rw [hs,hy]
  rfl

end AcuteSets
