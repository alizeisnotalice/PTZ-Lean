import GridSqrt.CoordinateLaw

/-! Actual mixed spacing expectation of sampled one-coordinate double and
single-to-double capture events. Draft source; no kernel PASS yet. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Real Set Filter
open scoped ENNReal

theorem prod_real_integral {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsFiniteMeasure ν]
    {E : Set (Ω×Θ)} (hE : MeasurableSet E) :
    (μ.prod ν).real E=∫ s,(ν.real ((fun t=>(s,t)) ⁻¹' E)) ∂μ := by
  have hm : Measurable (fun s=>ν ((fun t=>(s,t)) ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  rw [Measure.real,Measure.prod_apply hE,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _=>measureReal_nonneg)
      hm.ennreal_toReal.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro s
  exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm

theorem spacing_ae_support {m : ℕ} (hm : 4≤m) :
    ∀ᵐ s ∂spacingLaw m,s∈Set.Icc 0 (P m) := by
  have hp := P_pos hm
  rw [ae_iff]
  change spacingLaw m (Set.Icc 0 (P m))ᶜ=0
  unfold spacingLaw
  rw [FunLike.coe_add,Pi.add_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.restrict_apply measurableSet_Icc.compl]
  have hn : (0:ℝ)∉(Set.Icc 0 (P m))ᶜ := by simp [hp.le]
  have hEmpty : (Set.Icc 0 (P m))ᶜ∩Set.Ioo 0 (P m)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact hs.1 (Set.Ioo_subset_Icc_self hs.2)
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
    indicator_of_notMem hn,hEmpty,measure_empty]
  simp

theorem overlapTerm_integrable {m : ℕ} (hm : 4≤m) (p : ℝ) :
    Integrable (overlapTerm p) (spacingLaw m) := by
  have hμ : Integrable (overlapTerm p) (Measure.dirac (0:ℝ)) :=
    integrable_dirac (by finiteness)
  have hν : Integrable (overlapTerm p) (volume.restrict (Ioo 0 (P m))) :=
    ((overlapTerm_cont p).continuousOn (s:=Icc 0 (P m))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hν.smul_measure ENNReal.ofReal_ne_top)

theorem rawSpacing_measurable (m : ℕ) : Measurable (@rawSpacing m) := by
  unfold rawSpacing
  simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  fun_prop

theorem rawCenter_measurable (m : ℕ) : Measurable (@rawCenter m) := by
  unfold rawCenter
  have hk : Measurable (fun k : Fin m=>(k.val:ℝ)) := measurable_of_finite _
  exact (((hk.comp measurable_fst).comp measurable_snd).mul
    (rawSpacing_measurable m)).add (measurable_snd.comp measurable_snd)

theorem rawCapture_measurable (m : ℕ) (b : ℝ) : Measurable (@rawCapture m b) :=
  capture_measurable m (rawSpacing_measurable m) measurable_const (rawCenter_measurable m)

theorem coordLaw_probability {m : ℕ} (hm : 4≤m) {b : ℝ} (hb : 0<b) :
    IsProbabilityMeasure (coordLaw m b) := by
  letI := spacing_probability hm
  letI : IsProbabilityMeasure (siteLaw m) := ⟨site_mass (by omega)⟩
  letI : IsProbabilityMeasure (noiseLaw b) := ⟨noise_mass hb⟩
  unfold coordLaw
  infer_instance

/-- Factoring positive radius out of the overlap length. -/
theorem overlap_factor (p s : ℝ) :
    max ((2:ℝ)^p-(2:ℝ)^s) 0 =
      (2:ℝ)^p * overlapTerm p s := by
  have h : 0<(2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have he : (2:ℝ)^p*(2:ℝ)^(s-p)=(2:ℝ)^s := by
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),show p+(s-p)=s by ring]
  unfold overlapTerm
  rw [mul_max_of_nonneg _ _ h.le,mul_sub,mul_one,mul_zero,he]

theorem powTwo_lt_two {m : ℕ} (hm : 4≤m) {p : ℝ} (hp : p≤P m) :
    (2:ℝ)^p<2 := by
  calc
    (2:ℝ)^p < (2:ℝ)^(1:ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (hp.trans_lt (P_lt_one hm))
    _ = 2 := Real.rpow_one _

theorem powTwo_one_le {p : ℝ} (hp : 0≤p) : (1:ℝ)≤(2:ℝ)^p := by
  rw [←Real.rpow_zero (2:ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hp

/-- Actual probability of an old double, exactly p at side 2^p. -/
theorem raw_double_probability {m : ℕ} (hm : 4≤m) {p : ℝ}
    (hp : 0≤p) (hpP : p≤P m) :
    (coordLaw m ((2:ℝ)^p)).real {w | rawCapture ((2:ℝ)^p) w=2}=p := by
  let b := (2:ℝ)^p
  have hb : 0<b := by positivity
  have hb2 : b<2 := powTwo_lt_two hm hpP
  letI : IsProbabilityMeasure (siteLaw m) := ⟨site_mass (by omega)⟩
  letI : IsProbabilityMeasure (noiseLaw b) := ⟨noise_mass hb⟩
  have hE : MeasurableSet {w : CoordRaw m | rawCapture b w=2} :=
    (rawCapture_measurable m b) (measurableSet_singleton 2)
  unfold coordLaw
  rw [prod_real_integral _ _ hE]
  have he : (fun s => ((siteLaw m).prod (noiseLaw b)).real
      ((fun t => (s,t)) ⁻¹' {w : CoordRaw m | rawCapture b w=2})) =ᵐ[spacingLaw m]
      (fun s=>2*a m*overlapTerm p s) := by
    filter_upwards [spacing_ae_support hm] with s hs
    have hd1 : 1≤(2:ℝ)^s := powTwo_one_le hs.1
    have hh : b<2*(2:ℝ)^s := by linarith
    change (sampleLaw m b).real (pairDouble ((2:ℝ)^s) b)=_
    rw [fixed_spacing_double_probability hm (by positivity) hb hh]
    unfold b
    rw [overlap_factor]
    field_simp [hb.ne']
  rw [integral_congr_ae he,integral_const_mul]
  exact spacing_identity hm hp hpP

/-- Logarithmic midpoint parameter: side 2^q equals the arithmetic
midpoint of 2^p and 2^(p+u). -/
theorem midpoint_parameter {p u : ℝ} (hu : 0≤u) :
    let q := p+log (Z u)/ell
    p≤q ∧ q≤p+u ∧ (2:ℝ)^q=((2:ℝ)^p+(2:ℝ)^(p+u))/2 := by
  let q := p+log (Z u)/ell
  have htwo := powTwo_one_le hu
  have hz1 : 1≤Z u := by unfold Z;linarith
  have hz2 : Z u≤(2:ℝ)^u := by unfold Z;linarith
  have hz0 : 0<Z u := by linarith
  have hq1 : p≤q := le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hz1) ell_pos.le)
  have hq2 : q≤p+u := by
    unfold q
    apply add_le_add_right
    apply (div_le_iff₀ ell_pos).mpr
    have hl := Real.log_le_log hz0 hz2
    rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at hl
    simpa [ell] using hl
  have he : (2:ℝ)^(log (Z u)/ell)=Z u := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),←show ell=log 2 from rfl]
    rw [mul_div_cancel₀ _ ell_pos.ne',Real.exp_log hz0]
  refine ⟨hq1,hq2,?_⟩
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),he,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  unfold Z
  ring

/-- Literal actual joint-coordinate transition probability (first part
of Lemma 3.1). The fixed-spacing geometry and mixed-law identity are both
proved separately above. -/
theorem raw_transition_probability {m : ℕ} (hm : 4≤m) {p u : ℝ}
    (hp : 0≤p) (hu : 0≤u) (hpu : p+u≤P m) :
    (coordLaw m ((2:ℝ)^p)).real (transitionEvent m p u)=F p u := by
  let q := p+log (Z u)/ell
  let b := (2:ℝ)^p
  let c := (2:ℝ)^(p+u)
  have hq := midpoint_parameter (p:=p) hu
  have hpq : p≤q := hq.1
  have hqP : q≤P m := hq.2.1.trans hpu
  have hq0 := hp.trans hpq
  have hpP : p≤P m := (le_add_of_nonneg_right hu).trans hpu
  have hb : 0<b := by positivity
  have hbc : b≤c := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hc2 : c<2 := powTwo_lt_two hm hpu
  have hmid : (b+c)/2=(2:ℝ)^q := hq.2.2.symm
  have hmid' : (2:ℝ)^q=b*Z u := by
    rw [←hmid]
    unfold b c Z
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring
  letI : IsProbabilityMeasure (siteLaw m) := ⟨site_mass (by omega)⟩
  letI : IsProbabilityMeasure (noiseLaw b) := ⟨noise_mass hb⟩
  have hE : MeasurableSet (transitionEvent m p u) := by
    unfold transitionEvent
    exact ((rawCapture_measurable m b) (measurableSet_singleton 1)).inter
      ((rawCapture_measurable m c) (measurableSet_singleton 2))
  unfold coordLaw
  rw [prod_real_integral _ _ hE]
  have he : (fun s=>((siteLaw m).prod (noiseLaw b)).real
        ((fun t=>(s,t)) ⁻¹' transitionEvent m p u)) =ᵐ[spacingLaw m]
      (fun s=>2*a m*(Z u*overlapTerm q s-overlapTerm p s)) := by
    filter_upwards [spacing_ae_support hm] with s hs
    have hd1 : 1≤(2:ℝ)^s := powTwo_one_le hs.1
    have hc' : c<2*(2:ℝ)^s := by linarith
    change (sampleLaw m b).real (pairTransition ((2:ℝ)^s) b c)=_
    rw [fixed_spacing_transition_probability hm (by positivity) hb hbc hc',hmid,
      overlap_factor,show b=(2:ℝ)^p from rfl,overlap_factor,hmid']
    field_simp [show (2:ℝ)^p≠0 from hb.ne']
    ring
  rw [integral_congr_ae he,integral_const_mul,
    integral_sub ((overlapTerm_integrable hm q).const_mul _) (overlapTerm_integrable hm p),
    integral_const_mul]
  have h₁ := spacing_identity hm hq0 hqP
  have h₂ := spacing_identity hm hp hpP
  calc
    _ = Z u*(2*a m*(∫ s,overlapTerm q s ∂spacingLaw m)) -
          2*a m*(∫ s,overlapTerm p s ∂spacingLaw m) := by ring
    _ = Z u*q-p := by rw [h₁,h₂]
    _ = F p u := by unfold F q;ring

end GridSqrt
