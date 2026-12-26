import AcuteSets.ProjectionLaw

noncomputable section
namespace AcuteSets
open MeasureTheory Set Filter
open scoped ENNReal

variable {n : ℕ}

theorem sectionDensity_nonneg (C : Set (R193.Actual.RealCoords (n+1))) (x : ℝ) :
    0≤sectionDensity C x := mul_nonneg (inv_nonneg.mpr measureReal_nonneg) measureReal_nonneg

/-- Evenness and actual section log-concavity imply decreasing density
for nonnegative heights, including when the tail density vanishes. -/
theorem sectionDensity_antitone {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hsym : -C=C) : AntitoneOn (sectionDensity C) (Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with he|hlt
  · rw [he]
  have ht0 : 0<t := lt_of_le_of_lt hs hlt
  let a := (t+s)/(2*t)
  let b := (t-s)/(2*t)
  have ha : 0<a := div_pos (add_pos_of_pos_of_nonneg ht0 hs) (by positivity)
  have hb : 0<b := div_pos (sub_pos.mpr hlt) (by positivity)
  have hab : a+b=1 := by dsimp [a,b]; field_simp [ht0.ne'] <;> ring
  have he : a*t+b*(-t)=s := by dsimp [a,b]; field_simp [ht0.ne'] <;> ring
  have hh := sectionDensity_logconcave hC hconv t (-t) a b ha hb hab
  rw [sectionDensity_even hsym,←Real.rpow_add_of_nonneg (sectionDensity_nonneg C t) ha.le hb.le,
    hab,Real.rpow_one,he] at hh
  exact hh

/-- Actual normalized Pi-volume law has probability one. -/
theorem normalizedPi_probability {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) : IsProbabilityMeasure (normalizedPi C) := by
  refine ⟨?_⟩
  rw [normalizedPi,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hpos).1.ne' hC.measure_ne_top

/-- Integral of the actual marginal density is one, not postulated. -/
theorem sectionDensity_integral_one {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) : ∫ t, sectionDensity C t=1 := by
  letI := normalizedPi_probability hC hpos
  have h := projection_integral_density hC hpos (fun _=> (1:ℝ)) stronglyMeasurable_const
  simpa [integral_const] using h.symm

/-- Actual density is integrable because it is the probability density of
normalized volume. -/
theorem sectionDensity_integrable {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) : Integrable (sectionDensity C) volume := by
  letI := normalizedPi_probability hC hpos
  have h : Integrable (fun _ : ℝ=> (1:ℝ)) (volume.withDensity (sectionDensityENN C)) := by
    rw [←normalizedPi_first_law hC.measurableSet]
    haveI : IsProbabilityMeasure (Measure.map (fun x : R193.Actual.RealCoords (n+1)=>x 0)
      (normalizedPi C)) := isProbabilityMeasure_map (measurable_pi_apply 0).aemeasurable
    exact integrable_const _
  have hh := (integrable_withDensity_iff_integrable_smul' (sectionDensityENN_measurable hC.measurableSet)
    (ae_of_all _ (sectionDensityENN_lt_top hC hpos))).mp h
  simpa only [sectionDensityENN_toReal,smul_eq_mul,mul_one] using hh

/-- Actual unit-variance density is positive at every height u in [0,1].
For an even decreasing density, vanishing anywhere in that range would
force all probability into |x|<u and hence strictly lower variance. -/
theorem density_positive_unit_interval {g : ℝ→ℝ} (hg : ∀ t, 0≤g t)
    (heven : ∀ t, g (-t)=g t) (hmono : AntitoneOn g (Ici (0:ℝ)))
    (hi : Integrable g volume) (hi2 : Integrable (fun x=>x^2*g x) volume)
    (hint : ∫ x, g x=1) (hvar : ∫ x, x^2*g x=1)
    {u : ℝ} (hu : 0≤u) (hu1 : u≤1) : 0<g u := by
  by_contra! h
  have hz : g u=0 := le_antisymm h (hg u)
  have hout (x : ℝ) (hx : u≤|x|) : g x=0 := by
    have hh : g |x|≤g u := hmono hu (abs_nonneg x) hx
    have hh' : g |x|=0 := le_antisymm (hh.trans hz.le) (hg _)
    rcases le_or_gt 0 x with h|h
    · simpa [abs_of_nonneg h] using hh'
    · rwa [abs_of_neg h,heven] at hh'
  let F := fun x : ℝ => (1-x^2)*g x
  have hFi : Integrable F volume := by
    have h := hi.sub hi2
    convert h using 1
    funext x; dsimp [F]; ring
  have hFnonneg (x : ℝ) : 0≤F x := by
    by_cases hx : u≤|x|
    · simp [F,hout x hx]
    · have hx1 : |x|≤1 := (lt_of_not_ge hx).le.trans hu1
      have hsq : x^2≤1 := by simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg x) zero_le_one).2 hx1
      exact mul_nonneg (sub_nonneg.mpr hsq) (hg x)
  have hFzero : ∫ x, F x=0 := by
    have he : F=fun x=>g x-x^2*g x := by funext x; dsimp [F]; ring
    rw [he,integral_sub hi hi2,hint,hvar,sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hFnonneg) hFi).mp hFzero
  have hgae : g=ᵐ[(volume : Measure ℝ)] 0 := by
    filter_upwards [hae] with x hx
    by_cases hh : u≤|x|
    · exact hout x hh
    · have hx1 : |x|<1 := (lt_of_not_ge hh).trans_le hu1
      have hsq : x^2<1 := by
        have h := (sq_lt_sq₀ (abs_nonneg x) zero_le_one).2 hx1
        simpa [sq_abs] using h
      change (1-x^2)*g x=0 at hx
      exact (mul_eq_zero.mp hx).resolve_left (sub_pos.mpr hsq).ne'
  have hc := integral_congr_ae hgae
  rw [hint] at hc
  change 1=(∫ _ : ℝ,(0:ℝ)) at hc
  simp at hc

end AcuteSets
