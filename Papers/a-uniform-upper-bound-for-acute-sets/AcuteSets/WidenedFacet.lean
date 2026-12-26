import AcuteSets.FacetBoundary

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace Pointwise ENNReal Topology BigOperators
variable {n m : ℕ}

/-- Uniform relaxation of the actual unit-normal inequalities. -/
def widenedBody (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (s : ℝ) :=
  halfspaceBody N (fun i=>b i+s)

theorem halfspaceBody_isClosed (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) :
    IsClosed (halfspaceBody N b) := by
  have he : halfspaceBody N b=⋂ i,{x | ⟪N i,x⟫_ℝ≤b i} := by ext x; simp [halfspaceBody]
  rw [he]
  exact isClosed_iInter fun i=>isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem widenedBody_compact (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i) {s : ℝ} (hs : 0≤s) :
    IsCompact (widenedBody N b s) := by
  let l := Finset.univ.inf' Finset.univ_nonempty b
  have hl : 0<l := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
    change 0<Finset.univ.inf' Finset.univ_nonempty b
    rw [he]
    exact hb i
  let k := 1+s/l
  have hk : 0<k := by dsimp [k]; positivity
  apply (hC.smul k).of_isClosed_subset (halfspaceBody_isClosed N _)
  rw [←halfspaceBody_scale N b hk]
  intro x hx i
  have hi : l≤b i := Finset.inf'_le _ (Finset.mem_univ i)
  have hmul : s≤(s/l)*b i := by
    calc
      s=(s/l)*l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (div_nonneg hs hl.le)
  have hxi : ⟪N i,x⟫_ℝ≤b i+s := hx i
  change ⟪N i,x⟫_ℝ≤k*b i
  dsimp [k]
  calc
    _ ≤ b i+s := hxi
    _ ≤ b i+(s/l)*b i := add_le_add_left hmul _
    _ = _ := by ring

theorem outerParallel_subset_widened (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) {s : ℝ} (hs : 0≤s) :
    outerParallel (halfspaceBody N b) s⊆widenedBody N b s := by
  rintro x ⟨y,hy,w,⟨z,hz,rfl⟩,rfl⟩ i
  have hzn : ‖z‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hz
  have hi := real_inner_le_norm (N i) z
  rw [hN i,one_mul] at hi
  change ⟪N i,y+s • z⟫_ℝ≤b i+s
  rw [inner_add_right,real_inner_smul_right]
  have hiy := hy i
  have his := mul_le_mul_of_nonneg_left (hi.trans hzn) hs
  linarith

/-- Tangential projection of the relaxed halfspace body onto the original
supporting plane, constrained by the relaxed inequalities. -/
def wideFacetBase (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (s : ℝ) : Set (R193.Actual.RealCoords n) :=
  {z | facetPoint B (b i) z∈widenedBody N b s}

theorem wideFacetBase_compact (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (i : Fin (m+1)) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) {s : ℝ} (hs : 0≤s) :
    IsCompact (wideFacetBase N b i B s) := by
  apply (facetBase_compact_container N (fun j=>b j+s) (widenedBody_compact N b hC hb hs) B).of_isClosed_subset
  · exact (halfspaceBody_isClosed N _).preimage (facetPoint_continuous B _)
  · intro z hz
    refine ⟨facetPoint B (b i) z,hz,?_⟩
    change Fin.tail (basisCoords B (facetPoint B (b i) z))=z
    rw [facetPoint,(basisCoords B).apply_symm_apply]
    rfl

theorem wideFacetBase_mono (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    Monotone (wideFacetBase N b i B) := by
  intro s t h z hz j
  exact (hz j).trans (add_le_add_left h _)

/-- Each genuine expanded planar base converges in its own area to the
original closed face, and hence to the original open facet. -/
theorem wideFacetBase_limit (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (hp : Function.Injective (fun i=>(N i,b i))) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) :
    Tendsto (fun j=>volume.real (wideFacetBase N b i B (2*radiusEpsilon j))) atTop
      (𝓝 (volume.real (facetBase N b i B))) := by
  let F := fun j=>wideFacetBase N b i B (2*radiusEpsilon j)
  have hF (j : ℕ) := wideFacetBase_compact N b hC hb i B (s:=2*radiusEpsilon j) (mul_nonneg (by norm_num) (radiusEpsilon_pos j).le)
  have hm : Antitone F := fun _ _ h=>wideFacetBase_mono N b i B (mul_le_mul_of_nonneg_left (radiusEpsilon_anti h) (by norm_num))
  have he : (⋂ j,F j)=closedFacetBase N b i B := by
    ext z;constructor
    · intro hz k
      have hall (j : ℕ) : ⟪N k,facetPoint B (b i) z⟫_ℝ≤b k+2*radiusEpsilon j := (mem_iInter.mp hz j) k
      have hlim : Tendsto (fun j=>b k+2*radiusEpsilon j) atTop (𝓝 (b k)) := by
        convert tendsto_const_nhds.add (tendsto_const_nhds.mul radiusEpsilon_limit) using 1 <;> ring
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hall)
    · intro hz
      apply mem_iInter.mpr
      intro j k
      exact (hz k).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (radiusEpsilon_pos j).le))
  have hh := tendsto_measure_iInter_atTop (μ:=(volume : Measure (R193.Actual.RealCoords n)))
    (fun j=>(hF j).measurableSet.nullMeasurableSet) hm ⟨0,(hF 0).measure_ne_top⟩
  rw [he,measure_congr (closedFacetBase_ae_eq N b hN hb hp i B hB)] at hh
  exact (ENNReal.continuousAt_toReal (facetBase_finite N b hC i B)).tendsto.comp hh

end AcuteSets
