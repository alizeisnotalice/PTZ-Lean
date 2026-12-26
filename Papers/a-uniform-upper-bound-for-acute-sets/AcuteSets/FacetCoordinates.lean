import AcuteSets.TangentRadius

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal
variable {n m : ℕ}

/-- Actual area coordinates on the affine hyperplane normal to B₀. -/
def facetPoint (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h : ℝ)
    (z : R193.Actual.RealCoords n) : Point (n+1) := (basisCoords B).symm (realCons h z)

def facetNormalMap (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h : ℝ)
    (p : ℝ×R193.Actual.RealCoords n) : Point (n+1) := (basisCoords B).symm (realCons (h-p.1) p.2)

theorem facetPoint_continuous (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h : ℝ) :
    Continuous (facetPoint B h) := (basisCoords B).symm.continuous.comp (finCons_continuous h)

theorem facetPoint_plane (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h : ℝ)
    (z : R193.Actual.RealCoords n) : ⟪B 0,facetPoint B h z⟫_ℝ=h := by
  rw [←basisCoords_first,facetPoint,(basisCoords B).apply_symm_apply]
  rfl

theorem basisCoords_normal (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    basisCoords B (B 0)=realCons 1 0 := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [basisCoords_first,real_inner_self_eq_norm_sq,B.orthonormal.1]
    norm_num [realCons]
  · change B.repr (B 0) j.succ=0
    rw [B.repr_apply_apply]
    exact B.orthonormal.2 (Fin.succ_ne_zero _)

theorem facetNormalMap_eq (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h u : ℝ)
    (z : R193.Actual.RealCoords n) : facetNormalMap B h (u,z)=facetPoint B h z-u • B 0 := by
  apply (basisCoords B).injective
  rw [facetNormalMap,facetPoint,(basisCoords B).apply_symm_apply,map_sub,map_smul,(basisCoords B).apply_symm_apply,basisCoords_normal]
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [realCons]

theorem facetNormalMap_slack (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h u : ℝ)
    (z : R193.Actual.RealCoords n) : h-⟪B 0,facetNormalMap B h (u,z)⟫_ℝ=u := by
  rw [facetNormalMap_eq,inner_sub_right,real_inner_smul_right,facetPoint_plane,real_inner_self_eq_norm_sq,B.orthonormal.1]
  ring

/-- The normal-coordinate Jacobian is exactly one for the genuine
Lebesgue measures, not an assumed differential-geometric formula. -/
theorem facetNormalMap_preserving (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h : ℝ) :
    MeasurePreserving (facetNormalMap B h) ((volume : Measure ℝ).prod (volume : Measure (R193.Actual.RealCoords n))) volume := by
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hadd := measurePreserving_add_right (volume : Measure ℝ) h
  have h1 : MeasurePreserving (fun u : ℝ=>h-u) volume volume := by
    have hh := hadd.comp hneg
    have he : (fun u : ℝ=>h-u)=(fun x=>x+h) ∘ Neg.neg := by
      funext u; change h-u= -u+h; ring
    rw [he]
    exact hh
  have h2 := h1.prod (MeasurePreserving.id (volume : Measure (R193.Actual.RealCoords n)))
  have h3 := cons_preserving (n:=n)
  have h4 := (basisCoords_preserving B).symm (basisCoords B).toHomeomorph.toMeasurableEquiv
  exact h4.comp (h3.comp h2)

/-- Base of an open facet in the actual (d−1)-dimensional Lebesgue
coordinates; no fictitious ambient-d volume is used as surface area. -/
def facetBase (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) : Set (R193.Actual.RealCoords n) :=
  {z | facetPoint B (b i) z∈openFacet N b i}

theorem facetBase_measurable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) : MeasurableSet (facetBase N b i B) :=
  (openFacet_measurable N b i).preimage (facetPoint_continuous B _).measurable

theorem facetBase_subset_compact (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    facetBase N b i B⊆(Fin.tail ∘ basisCoords B) '' halfspaceBody N b := by
  intro z hz
  have hy : facetPoint B (b i) z∈halfspaceBody N b := openFacet_subset_body N b i hz
  refine ⟨facetPoint B (b i) z,hy,?_⟩
  change Fin.tail (basisCoords B (facetPoint B (b i) z))=z
  rw [facetPoint,(basisCoords B).apply_symm_apply]
  rfl

theorem facetBase_compact_container (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    IsCompact ((Fin.tail ∘ basisCoords B) '' halfspaceBody N b) := by
  apply hC.image
  apply Continuous.comp _ (basisCoords B).continuous
  exact continuous_pi fun i=>continuous_apply (i.succ)

theorem facetBase_finite (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (i : Fin (m+1)) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    volume (facetBase N b i B)≠∞ := measure_ne_top_of_subset (facetBase_subset_compact N b i B) (facetBase_compact_container N b hC B).measure_ne_top

/-- Exact preimage of the interior erosion's nearest-facet region.
The Jacobian coordinates range over the literal area base and the
half-open interval [v,R(y)), with no missing positive-measure region. -/
theorem facetNormal_eroded_preimage (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (i : Fin (m+1)) (hne : (positiveCoeffs N i).Nonempty)
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) {v : ℝ} (hv : 0≤v) :
    facetNormalMap B (b i) ⁻¹' (erodedBody N b v∩nearestRegion N b i)=
      {p : ℝ×R193.Actual.RealCoords n | p.2∈facetBase N b i B ∧ v≤p.1 ∧ p.1<tangentRadius N b i hne (facetPoint B (b i) p.2)} := by
  ext p
  let x := facetNormalMap B (b i) p
  let y := facetPoint B (b i) p.2
  have hxe : x=y-p.1 • N i := by change facetNormalMap B (b i) (p.1,p.2)=_;rw [facetNormalMap_eq,hB]
  have hsi : slack N b i x=p.1 := by
    unfold slack
    rw [←hB]
    exact facetNormalMap_slack B (b i) p.1 p.2
  constructor
  · rintro ⟨hxE,hxn⟩
    have hu : v≤p.1 := by
      have hh := hxE i
      change ⟪N i,x⟫_ℝ≤b i-v at hh
      change b i-⟪N i,x⟫_ℝ=p.1 at hsi
      linarith
    have hm : minSlack N b x=slack N b i x := by
      apply le_antisymm (minSlack_le N b x i)
      obtain ⟨j,hj⟩ := minSlack_attained N b x
      rw [hj]
      by_cases he : j=i
      · rw [he]
      · exact (hxn.2 j he).le
    have hs : ∀ j,j≠i→minSlack N b x<slack N b j x := by intro j hj;rw [hm];exact hxn.2 j hj
    have hcoord := uniqueSlack_normal_coordinates N b hN hxn.1 i hm hs
    rw [hm,hsi] at hcoord
    have hy : y∈openFacet N b i := by
      have he : x+p.1 • N i=y := by rw [hxe]; module
      rw [←he]
      exact hcoord.1
    have hnearest : y-p.1 • N i∈nearestRegion N b i := hxe ▸ hxn
    exact ⟨hy,hu,(normal_parameter_nearest N b hN i hne hy (hv.trans hu)).mp hnearest⟩
  · rintro ⟨hy,hu,hr⟩
    have hy' : y∈openFacet N b i := hy
    have hnear : x∈nearestRegion N b i := hxe.symm ▸ (normal_parameter_nearest N b hN i hne hy' (hv.trans hu)).mpr hr
    refine ⟨?_,hnear⟩
    intro j
    have hh : p.1≤slack N b j x := by
      rw [←hsi]
      by_cases he : j=i
      · rw [he]
      · exact (hnear.2 j he).le
    change ⟪N j,x⟫_ℝ≤b j-v
    change p.1≤b j-⟪N j,x⟫_ℝ at hh
    linarith

end AcuteSets
