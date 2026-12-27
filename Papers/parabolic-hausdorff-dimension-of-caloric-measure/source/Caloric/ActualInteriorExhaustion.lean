import Caloric.ActualPotentialContinuity

/-! Actual compact-horizon interior distance exhaustion of arbitrary
open domains. Proved pathwise even for infinite exit. This allows
finite-grid optional stopping outside the source with a positive
spatial/time gap and then convergence to the exact first exit.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def innerDistanceDomain {n : ℕ} (Ω : Set (SpaceTime n)) (δ : ℝ) :=
  {z | δ < infDist z Ωᶜ}

theorem innerDistanceDomain_open {n : ℕ} (Ω : Set (SpaceTime n)) (δ : ℝ) :
    IsOpen (innerDistanceDomain Ω δ) :=
  isOpen_lt continuous_const (continuous_infDist_pt Ωᶜ)

theorem innerDistanceDomain_subset {n : ℕ} (Ω : Set (SpaceTime n)) {δ : ℝ} (hδ : 0≤δ) :
    innerDistanceDomain Ω δ⊆Ω := by
  intro z hz
  by_contra! h
  have he : infDist z Ωᶜ=0 := infDist_zero_of_mem h
  change δ < infDist z Ωᶜ at hz
  linarith

theorem exitTime_mono_domain {n : ℕ} {c : Clock} {D Ω : Set (SpaceTime n)} (hD : IsOpen D)
    (hΩ : IsOpen Ω) (hsub : D⊆Ω) (z : SpaceTime n) (p : SpatialPath n) :
    exitTime c D z p≤exitTime c Ω z p := by
  by_cases h : exitTime c Ω z p=∞
  · rw [h];exact le_top
  · have hleast := exitTime_isLeast hΩ h
    rw [←ENNReal.coe_toNNReal h]
    apply (exitTime_le_iff_hit hD z p _).2
    refine ⟨_,le_rfl,?_⟩
    exact fun hm=>hleast.1 (hsub hm)

def cappedExitTime {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (p : SpatialPath n) (T : ℝ≥0) : ℝ≥0 :=
  (min (exitTime c Ω z p) (T:ℝ≥0∞)).toNNReal

theorem cappedExitTime_coe {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (p : SpatialPath n) (T : ℝ≥0) :
    (cappedExitTime c Ω z p T:ℝ≥0∞)=min (exitTime c Ω z p) (T:ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

theorem cappedExitTime_le_horizon {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (p : SpatialPath n) (T : ℝ≥0) : cappedExitTime c Ω z p T≤T := by
  exact_mod_cast ((cappedExitTime_coe c Ω z p T).le.trans (min_le_right _ _))

theorem cappedExitTime_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω)
    (z : SpaceTime n) (T : ℝ≥0) : Measurable (fun p=>cappedExitTime c Ω z p T) :=
  ENNReal.measurable_toNNReal.comp ((exitTime_measurable hΩ z).min measurable_const)

/-- Genuine positive minimal separation of a finite continuous
trajectory segment entirely inside an open domain. -/
theorem past_segment_positive_distance {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (z : SpaceTime n) (p : SpatialPath n) {a : ℝ≥0}
    (ha : (a:ℝ≥0∞)<exitTime c Ω z p) :
    ∃ δ>0,∀ u≤a,δ ≤ infDist (trajectory c z p u) Ωᶜ := by
  let F (u : ℝ≥0) := infDist (trajectory c z p u) Ωᶜ
  have hF : Continuous F := (continuous_infDist_pt Ωᶜ).comp (continuous_trajectory c z p)
  have hpos (u : ℝ≥0) (hu : u≤a) : 0<F u := by
    apply (hΩ.isClosed_compl.notMem_iff_infDist_pos hC).mp
    intro h
    exact ha.not_ge ((exitTime_le_iff_hit hΩ z p a).2 ⟨u,hu,h⟩)
  have hN : (Icc (0:ℝ≥0) a).Nonempty := ⟨0,le_rfl,zero_le⟩
  obtain ⟨u,hu,hmin⟩ := (isCompact_Icc (a:=0) (b:=a)).exists_isMinOn hN hF.continuousOn
  refine ⟨F u,hpos u hu.2,fun t ht=>hmin ⟨zero_le,ht⟩⟩

def interiorScale (j : ℕ) : ℝ := 1/((j:ℝ)+1)

theorem interiorScale_pos (j : ℕ) : 0 < interiorScale j := by unfold interiorScale;positivity

theorem interiorScale_tendsto : Tendsto interiorScale atTop (𝓝 0) := by
  unfold interiorScale
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))

/-- True convergence of capped interior-exhaustion exit times along
every physical continuous path. It only uses open topology and
positive compact past distance, including infinite original exit. -/
theorem cappedExitTime_inner_tendsto {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (z : SpaceTime n) (p : SpatialPath n) (T : ℝ≥0) :
    Tendsto (fun j=>cappedExitTime c (innerDistanceDomain Ω (interiorScale j)) z p T)
      atTop (𝓝 (cappedExitTime c Ω z p T)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hcap : (a:ℝ≥0∞)<min (exitTime c Ω z p) (T:ℝ≥0∞) := by
      rw [←cappedExitTime_coe]
      exact_mod_cast ha
    have hlt := lt_min_iff.mp hcap
    obtain ⟨δ,hδ,hsep⟩ := past_segment_positive_distance hΩ hC z p hlt.1
    filter_upwards [interiorScale_tendsto.eventually_lt_const hδ] with j hj
    have hτ : (a:ℝ≥0∞)<exitTime c (innerDistanceDomain Ω (interiorScale j)) z p := by
      apply lt_of_not_ge
      intro h
      obtain ⟨u,hu,hout⟩ := (exitTime_le_iff_hit (innerDistanceDomain_open Ω _) z p a).1 h
      apply hout
      exact hj.trans_le (hsep u hu)
    have hh := lt_min hτ hlt.2
    rw [←cappedExitTime_coe] at hh
    exact_mod_cast hh
  · intro a ha
    exact Eventually.of_forall (fun j=>by
      have hm := exitTime_mono_domain (c:=c) (innerDistanceDomain_open Ω _) hΩ
        (innerDistanceDomain_subset Ω (interiorScale_pos j).le) z p
      have h' := min_le_min hm (le_rfl : (T:ℝ≥0∞)≤T)
      rw [←cappedExitTime_coe,←cappedExitTime_coe] at h'
      have h'' : cappedExitTime c (innerDistanceDomain Ω (interiorScale j)) z p T≤
          cappedExitTime c Ω z p T := by exact_mod_cast h'
      exact h''.trans_lt ha)

end Caloric.Actual
