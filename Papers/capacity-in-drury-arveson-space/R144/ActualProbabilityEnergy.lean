import R144.ActualCapacity

/-! True measure energy on a compact subspace of the Hilbert unit ball,
equivalent to the convex-hull receiver. -/
namespace R144.Actual
open MeasureTheory Set Complex Filter
open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
local instance druryRealEnergy : InnerProductSpace ℝ (DruryHilbert H) :=
  InnerProductSpace.rclikeToReal ℂ _

def probEnergy (E : Set (Ball H)) (ν : Measure E) : ℝ :=
  ∫ x : E, ∫ y : E, R x.val.val y.val.val ∂ν ∂ν

def barycenter (E : Set (Ball H)) (ν : Measure E) : DruryHilbert H :=
  ∫ x : E, kernelVector x.val ∂ν

lemma kernel_integrable_compact {E : Set (Ball H)} (hE : IsCompact E)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    Integrable (fun x : E=>kernelVector x.val) ν := by
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  exact (kernelVector_continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Actual double Bochner energy identity for every Borel probability on
the compact subset, using the previously constructed reproducing Hilbert
space. -/
theorem actual_probability_energy {E : Set (Ball H)} (hE : IsCompact E)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    probEnergy E ν=‖barycenter E ν‖^2 := by
  have hi := kernel_integrable_compact hE ν
  unfold probEnergy barycenter
  rw [←real_inner_self_eq_norm_sq]
  have hinner : ∀ x : E, (∫ y : E,R x.val.val y.val.val ∂ν) =
      ⟪kernelVector x.val,∫ y : E,kernelVector y.val ∂ν⟫_ℝ := by
    intro x
    have h := integral_inner (𝕜:=ℝ) hi (kernelVector x.val)
    convert h using 1
    congr 1
    funext y
    change R x.val.val y.val.val=(⟪kernelVector x.val,kernelVector y.val⟫_ℂ).re
    rw [kernelVector_inner]
    rfl
  simp_rw [hinner]
  have hh : (fun x : E=>⟪kernelVector x.val,∫ y : E,kernelVector y.val ∂ν⟫_ℝ) =
      fun x : E=>⟪∫ y : E,kernelVector y.val ∂ν,kernelVector x.val⟫_ℝ := by
    funext x
    exact real_inner_comm _ _
  rw [show (fun x : E=>⟪kernelVector x.val,∫ y : E,kernelVector y.val ∂ν⟫_ℝ)=_ from hh]
  exact integral_inner (𝕜:=ℝ) hi _

lemma barycenter_mem_closedHull {E : Set (Ball H)} (hE : IsCompact E)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    barycenter E ν∈closedKernelHull E := by
  apply Convex.integral_mem (convex_convexHull _ _).closure isClosed_closure
  · exact ae_of_all ν (fun x=>subset_closure (subset_convexHull ℝ _ ⟨x.val,x.prop,rfl⟩))
  · exact kernel_integrable_compact hE ν

def atomicLaw {E : Set (Ball H)} (S : Finset (Ball H))
    (hS : (S:Set (Ball H))⊆E) (w : Ball H→ℝ) : Measure E :=
  ∑ x : {x // x∈S}, ENNReal.ofReal (w x.val) • Measure.dirac (⟨x.val,hS x.prop⟩ : E)

lemma atomicLaw_probability {E : Set (Ball H)} {S : Finset (Ball H)}
    (hS : (S:Set (Ball H))⊆E) {w : Ball H→ℝ}
    (hw : ∀ z∈S,0≤w z) (hm : atomicMass S w=1) :
    IsProbabilityMeasure (atomicLaw S hS w) := by
  constructor
  unfold atomicLaw
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>hw _ i.prop)]
  have hsum : (∑ i : {x // x∈S},w i.val)=1 := by
    rw [←Finset.sum_subtype S (fun _=>Iff.rfl)]
    exact hm
  rw [hsum,ENNReal.ofReal_one]

lemma atomicLaw_barycenter {E : Set (Ball H)} {S : Finset (Ball H)}
    (hS : (S:Set (Ball H))⊆E) {w : Ball H→ℝ} (hw : ∀ z∈S,0≤w z) :
    barycenter E (atomicLaw S hS w)=atomicVector S w := by
  unfold barycenter atomicLaw
  rw [integral_finset_sum_measure]
  · calc
      _ = ∑ i : {x // x∈S},(w i.val:ℂ) • kernelVector i.val := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw _ i.prop)]
        rfl
      _ = _ := by
        unfold atomicVector
        exact (Finset.sum_subtype S (fun _=>Iff.rfl) (fun z => (w z:ℂ) • kernelVector z)).symm
  · intro i hi
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The set of genuine probability energies of Borel probabilities on E,
where the subtype is its Borel subspace. This is the paper's P(E). -/
def energySet (E : Set (Ball H)) : Set ℝ :=
  {v | ∃ ν : Measure E, IsProbabilityMeasure ν ∧ v=probEnergy E ν}

def probabilityCapacity (E : Set (Ball H)) : ℝ := by
  classical
  exact if E.Nonempty then (sInf (energySet E))⁻¹ else 0

/-- Equality of infimum capacity for actual Borel probabilities to the
closed convex-hull capacity. No probability compactness or unverified
equilibrium measure existence premise. -/
theorem actual_capacity_eq_hull {E : Set (Ball H)} (hE : IsCompact E) :
    probabilityCapacity E=hullCapacity E := by
  classical
  by_cases hn : E.Nonempty
  · obtain ⟨p,hp,hmin,hU,hpos,hcap⟩ := exists_hull_projection hn
    have hlow : ∀ v∈energySet E,‖p‖^2≤v := by
      rintro v ⟨ν,hν,rfl⟩
      letI := hν
      rw [actual_probability_energy hE ν]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ (barycenter_mem_closedHull hE ν)) _
    have hbdd : BddBelow (energySet E) := ⟨‖p‖^2,hlow⟩
    have hne : (energySet E).Nonempty := by
      obtain ⟨x,hx⟩ := hn
      let ν : Measure E := Measure.dirac ⟨x,hx⟩
      exact ⟨probEnergy E ν,ν,inferInstance,rfl⟩
    have hinf : sInf (energySet E)=‖p‖^2 := by
      apply le_antisymm ?_ (le_csInf hne hlow)
      by_contra h
      have hstrict : ‖p‖^2<sInf (energySet E) := lt_of_not_ge h
      have hopen : IsOpen {q : DruryHilbert H | ‖q‖^2<sInf (energySet E)} :=
        isOpen_lt (continuous_norm.pow 2) continuous_const
      obtain ⟨q,hqOpen,hqHull⟩ := (mem_closure_iff.mp hp) _ hopen hstrict
      obtain ⟨S,hS,hq⟩ := convexHull_kernel_finite hqHull
      obtain ⟨w,hw,hm,hv⟩ := hull_iff_weights.mp hq
      let ν := atomicLaw S hS w
      letI := atomicLaw_probability hS hw hm
      have hqE : ‖q‖^2∈energySet E := by
        refine ⟨ν,inferInstance,?_⟩
        rw [actual_probability_energy hE ν,show ν=atomicLaw S hS w from rfl,atomicLaw_barycenter hS hw,hv]
      have hf := csInf_le hbdd hqE
      exact (not_lt_of_ge hf) hqOpen
    rw [probabilityCapacity,if_pos hn,hinf,hcap]
  · rw [probabilityCapacity,hullCapacity,if_neg hn,if_neg hn]

end
end R144.Actual
