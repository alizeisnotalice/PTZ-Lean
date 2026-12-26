import AcuteSets.GaussianNull

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped Pointwise ENNReal BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}
attribute [local instance] Classical.propDecidable

theorem hitProbability_packCell (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    (p z : Point (n+1)) (t : ℝ) :
    hitProbability (packCell W lam S p) t z=hitProbability (secondBody W lam S) t (z-secondMap W lam p) := by
  unfold hitProbability
  congr 1
  ext g
  change z+t • g∈packCell W lam S p↔z-secondMap W lam p+t • g∈secondBody W lam S
  rw [mem_packCell_iff]
  rw [show z+t • g-secondMap W lam p=z-secondMap W lam p+t • g by module]

/-- Actual entry probability into the union of genuinely packed closed
cells is the sum of their entry probabilities, pointwise for t>0.
All overlap nullity is transported through the true Gaussian measure. -/
theorem hitProbability_union (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point (n+1)))) {t : ℝ} (ht : 0<t) (z : Point (n+1)) :
    hitProbability (packingUnion W lam S) t z=∑ p : ↥S,hitProbability (packCell W lam S p) t z := by
  let f := fun p : ↥S=>(fun g : Point (n+1)=>z+t • g) ⁻¹' packCell W lam S p
  have hh := measureReal_biUnion_finset₀ (μ:=standardGaussian (n+1)) (s:=Finset.univ) (f:=f)
    (fun p _ q _ hpq=>by
      have hnull : volume (packCell W lam S p∩packCell W lam S q)=0 := packCell_pairwise W hlam hS hpq
      change standardGaussian (n+1) ((fun g : Point (n+1)=>z+t • g) ⁻¹' (packCell W lam S p∩packCell W lam S q))=0
      exact gaussian_hit_null hnull z ht)
    (fun p _=>((packCell_compact W lam S p).measurableSet.preimage (continuous_const.add (continuous_const.smul continuous_id)).measurable).nullMeasurableSet)
    (fun _ _=>measure_ne_top _ _)
  have he : (⋃ p∈(Finset.univ:Finset ↥S),f p)=(fun g : Point (n+1)=>z+t • g) ⁻¹' packingUnion W lam S := by
    ext g
    simp [f,packingUnion]
  rw [he] at hh
  exact hh

/-- Source survival integrand in the literal common exterior packing,
after translating the p-th term by Tp. -/
def survivingIntegrand (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    (S : Finset (Point (n+1))) (p : Point (n+1)) (t : ℝ) (x : Point (n+1)) : ℝ :=
  if secondMap W lam p+x∉openPacking W lam S then hitProbability (secondBody W lam S) t x else 0

theorem openPacking_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) :
    MeasurableSet (openPacking W lam S) := (isOpen_iUnion fun _=>isOpen_interior).measurableSet

theorem survivingIntegrand_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    (p : Point (n+1)) (t : ℝ) :
    Measurable (survivingIntegrand W lam S p t) :=
  (hitProbability_measurable (secondBody_compact W lam (S:=S)).measurableSet t).piecewise
    ((openPacking_measurable W lam (S:=S)).compl.preimage (continuous_const.add continuous_id).measurable) measurable_const

theorem survivingIntegrand_integrable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    (p : Point (n+1)) (t : ℝ) :
    Integrable (survivingIntegrand W lam S p t) volume := by
  have hi := integrableOn_univ.mp (hitProbability_integrable (secondBody_compact W lam (S:=S)) MeasurableSet.univ t)
  apply hi.mono' (survivingIntegrand_measurable W lam p t).aestronglyMeasurable
  apply ae_of_all
  intro x
  unfold survivingIntegrand
  split
  · rw [Real.norm_eq_abs,abs_of_nonneg (hitProbability_nonneg _ _ _)]
  · simp [hitProbability_nonneg]

theorem translated_packCell_integral (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    (p : Point (n+1)) (t : ℝ) :
    (∫ z in (packingUnion W lam S)ᶜ,hitProbability (packCell W lam S p) t z)=
      ∫ x,survivingIntegrand W lam S p t x := by
  let V := packingUnion W lam S
  let U := openPacking W lam S
  have hU : MeasurableSet U := openPacking_measurable W lam
  have hae : Vᶜ=ᵐ[(volume : Measure (Point (n+1)))] Uᶜ := by
    filter_upwards [packingUnion_open_ae W lam (S:=S)] with z hz
    exact congrArg Not hz
  rw [setIntegral_congr_set hae,←integral_indicator hU.compl]
  let a := secondMap W lam p
  have hpres := measurePreserving_add_left (volume : Measure (Point (n+1))) a
  have he : (fun x : Point (n+1)=>Uᶜ.indicator (hitProbability (packCell W lam S p) t) (a+x))=
      survivingIntegrand W lam S p t := by
    funext x
    rw [survivingIntegrand]
    by_cases hx : a+x∉U
    · rw [indicator_of_mem (show a+x∈Uᶜ from hx),if_pos hx,hitProbability_packCell]
      congr 1
      change a+x-a=x
      abel
    · rw [indicator_of_notMem (show a+x∉Uᶜ from hx),if_neg hx]
  rw [←he]
  exact (hpres.integral_comp (Homeomorph.addLeft a).measurableEmbedding _).symm

/-- All translated survival integrands vanish on the interior of C.
The true boundary has Lebesgue measure zero, so their full-space
integrals equal their true exterior integrals. -/
theorem survivingIntegrand_exterior (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    {p : Point (n+1)} (hp : p∈S) (t : ℝ) :
    (∫ x,survivingIntegrand W lam S p t x)=
      ∫ x in (secondBody W lam S)ᶜ,survivingIntegrand W lam S p t x := by
  let C := secondBody W lam S
  have hc := secondBody_compact W lam (S:=S)
  have hfront := (secondBody_convex W lam (S:=S)).addHaar_frontier volume
  rw [frontier,hc.isClosed.closure_eq] at hfront
  have hae : ∀ᵐ x ∂(volume : Measure (Point (n+1))),x∈C→x∈interior C := by
    rw [ae_iff]
    have he : {x : Point (n+1) | ¬(x∈C→x∈interior C)}=C\interior C := by ext x;simp
    rwa [he]
  rw [←integral_indicator hc.measurableSet.compl]
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  by_cases h : x∈C
  · have hy : secondMap W lam p+x∈openPacking W lam S := by
      refine mem_iUnion.mpr ⟨⟨p,hp⟩,(mem_packCell_interior_iff W lam p _).mpr ?_⟩
      rw [show secondMap W lam p+x-secondMap W lam p=x by module]
      exact hx h
    change survivingIntegrand W lam S p t x=Cᶜ.indicator (survivingIntegrand W lam S p t) x
    rw [indicator_of_notMem (show x∉Cᶜ from not_not.mpr h),survivingIntegrand,if_neg (not_not.mpr hy)]
  · exact (indicator_of_mem (show x∈Cᶜ from h) _).symm

end AcuteSets
