import R193.ActualLaw

/-! Actual measure and stochastic comparison bridges. Not Fradelizi's
geometric theorem itself. -/
namespace R193.Actual
open MeasureTheory Set Real Filter
open scoped ENNReal

/-- Layer-cake comparison of actual nonnegative random variables, including
different probability spaces. No scalar moment comparisons are assumed. -/
theorem integral_rpow_le_of_tail
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : Measurable f) (hg : Measurable g)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[ν] g)
    (hfi : Integrable (fun x => f x ^ r) μ)
    (hgi : Integrable (fun x => g x ^ r) ν)
    (htail : ∀ t > 0, μ {x | t < f x} ≤ ν {x | t < g x}) :
    (∫ x, f x ^ r ∂μ) ≤ ∫ x, g x ^ r ∂ν := by
  have hf' : ∀ᵐ x ∂μ, 0 ≤ f x ^ r := hf0.mono fun x hx => Real.rpow_nonneg hx _
  have hg' : ∀ᵐ x ∂ν, 0 ≤ g x ^ r := hg0.mono fun x hx => Real.rpow_nonneg hx _
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hg')).mp
  rw [ofReal_integral_eq_lintegral_ofReal hfi hf',
      ofReal_integral_eq_lintegral_ofReal hgi hg',
      lintegral_rpow_eq_lintegral_meas_lt_mul μ hf0 hf.aemeasurable hr,
      lintegral_rpow_eq_lintegral_meas_lt_mul ν hg0 hg.aemeasurable hr]
  apply mul_le_mul_left'
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_le_mul_right' (htail t ht) _

lemma measureReal_Iic_of_survival (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    ν.real (Iic t) = 1 - ν.real (Ioi t) := by
  have h := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iic (a := t))
  rw [compl_Iic, measureReal_univ_eq_one] at h
  linarith

theorem exponentialLaw_cdf_le (t : ℝ) (ht : 0 ≤ t) :
    exponentialLaw.real (Iic t) ≤ t := by
  rw [measureReal_Iic_of_survival, exponentialLaw_survival]
  exact expCdf_le_self ht

theorem simplexLaw_cdf_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    (simplexLaw n).real (Iic t) ≤ t := by
  letI := simplexLaw_probability hn
  rw [measureReal_Iic_of_survival, simplexLaw_survival hn]
  exact simplexCdf_le_self hn ht

theorem exponentialLaw_quantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ t > 0, exponentialLaw.real (Iic t) = p := by
  refine ⟨tailTransform 0 (1-p), ?_, ?_⟩
  · rw [tailTransform_zero]; linarith [Real.log_neg (by linarith : 0 < 1-p) (by linarith)]
  · rw [measureReal_Iic_of_survival, exponentialLaw_survival,
        expSurv_tailTransform_zero (by linarith : 0 < 1-p) (by linarith)]
    ring

theorem simplexLaw_quantile {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ t > 0, (simplexLaw n).real (Iic t) = p := by
  letI := simplexLaw_probability hn
  have hnp : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hθ : 0 < (1/(n:ℝ)) := by positivity
  refine ⟨tailTransform (1/(n:ℝ)) (1-p), ?_, ?_⟩
  · rw [tailTransform_pos hθ.ne']
    have hpow := Real.rpow_lt_rpow (by linarith : 0 ≤ 1-p) (by linarith : 1-p < 1) hθ
    rw [Real.one_rpow] at hpow
    exact div_pos (sub_pos.mpr hpow) hθ
  · rw [measureReal_Iic_of_survival, simplexLaw_survival hn,
        simplexSurv_tailTransform hn (by linarith : 0 < 1-p) (by linarith)]
    ring

set_option maxHeartbeats 1600000 in
/-- Lower moment on the *actual* truncated set, using only CDF <= identity;
derived without a quantile or abstract E_below hypothesis. -/
theorem actual_truncated_moment_lower
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {t h : ℝ}
    (hh : 0 < h)
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ => w ^ h) ν)
    (hCDF : ∀ s ≥ 0, ν.real (Iic s) ≤ s) :
    (ν.real (Iic t)) ^ (h+1)/(h+1) ≤
      ∫ w in Iic t, w ^ h ∂ν := by
  let p := ν.real (Iic t)
  have hp : 0 ≤ p := by positivity
  let uniformPart : Measure ℝ := volume.restrict (Ioc 0 p)
  have hi : Integrable (fun x : ℝ => x^h) uniformPart := by
    have h0 : IntegrableOn (fun x : ℝ => x^h) (Icc 0 p) volume :=
      ContinuousOn.integrableOn_compact isCompact_Icc
        (Real.continuous_rpow_const hh.le).continuousOn
    exact h0.mono_set Ioc_subset_Icc_self
  have htail : ∀ s > 0, uniformPart {x : ℝ | s < x} ≤
      (ν.restrict (Iic t)) {x : ℝ | s < x} := by
    intro s hs
    change (volume.restrict (Ioc 0 p)) (Ioi s) ≤ (ν.restrict (Iic t)) (Ioi s)
    rw [Measure.restrict_apply measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      max_eq_right hs.le, Real.volume_Ioc]
    have h_union : Iic t ⊆ Iic s ∪ (Ioi s ∩ Iic t) := by
      intro x hx
      by_cases hxs : x ≤ s
      · exact Or.inl hxs
      · exact Or.inr ⟨lt_of_not_ge hxs, hx⟩
    have h1 := measureReal_mono (μ := ν) h_union
    have h2 := measureReal_union_le (μ := ν) (Iic s) (Ioi s ∩ Iic t)
    have hlower : p-s ≤ ν.real (Ioi s ∩ Iic t) := by
      dsimp [p]
      linarith [hCDF s hs.le]
    rw [Measure.restrict_apply measurableSet_Ioi]
    change ENNReal.ofReal (p-s) ≤ ν (Ioi s ∩ Iic t)
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hlower
  have hcomp := integral_rpow_le_of_tail hh measurable_id measurable_id
    (ae_restrict_of_forall_mem (μ:=volume) measurableSet_Ioc (fun x hx => hx.1.le))
    (ae_restrict_of_ae hν0) hi hνi.integrableOn htail
  -- The comparison left side is the exact uniform sublevel moment.
  change (∫ x in Ioc 0 p, x ^ h) ≤ ∫ w in Iic t, w ^ h ∂ν at hcomp
  rw [← intervalIntegral.integral_of_le hp, integral_rpow (Or.inl (by linarith : -1 < h))] at hcomp
  simpa [p, Real.zero_rpow (by linarith : h+1 ≠ 0)] using hcomp



theorem actual_total_moment_lower
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {h : ℝ}
    (hh : 0 < h)
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ => w ^ h) ν)
    (hCDF : ∀ s ≥ 0, ν.real (Iic s) ≤ s) :
    1 / (h+1) ≤ ∫ w, w ^ h ∂ν := by
  let uniformPart : Measure ℝ := volume.restrict (Ioc 0 1)
  have hi : Integrable (fun x : ℝ => x^h) uniformPart := by
    have h0 : IntegrableOn (fun x : ℝ => x^h) (Icc 0 1) volume :=
      ContinuousOn.integrableOn_compact isCompact_Icc
        (Real.continuous_rpow_const hh.le).continuousOn
    exact h0.mono_set Ioc_subset_Icc_self
  have htail : ∀ s > 0, uniformPart {x : ℝ | s < x} ≤ ν {x : ℝ | s < x} := by
    intro s hs
    change (volume.restrict (Ioc 0 1)) (Ioi s) ≤ ν (Ioi s)
    rw [Measure.restrict_apply measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      max_eq_right hs.le, Real.volume_Ioc]
    have h := measureReal_Iic_of_survival ν s
    have hlower : 1-s ≤ ν.real (Ioi s) := by linarith [hCDF s hs.le]
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hlower
  have hcomp := integral_rpow_le_of_tail hh measurable_id measurable_id
    (ae_restrict_of_forall_mem (μ:=volume) measurableSet_Ioc (fun x hx => hx.1.le))
    hν0 hi hνi htail
  change (∫ x in Ioc 0 (1:ℝ), x ^ h) ≤ ∫ w, w ^ h ∂ν at hcomp
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      integral_rpow (Or.inl (by linarith : -1 < h))] at hcomp
  simpa [Real.zero_rpow (by linarith : h+1 ≠ 0)] using hcomp

/-- Actual L^r size on any measure space, including 0<r<1. -/
noncomputable def momentNorm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Z : α → ℝ) (r : ℝ) : ℝ :=
  (∫ x, Z x ^ r ∂μ) ^ (1/r)

theorem momentNorm_rpow_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {Z : α → ℝ} {r : ℝ} (hr : 0 < r)
    (hZ0 : ∀ x, 0 ≤ Z x) :
    (momentNorm μ Z r) ^ r = ∫ x, Z x ^ r ∂μ := by
  unfold momentNorm
  have hnn : 0 ≤ ∫ x, Z x ^ r ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hZ0 x) _
  rw [one_div, Real.rpow_inv_rpow hnn hr.ne']

lemma exists_chebT_eval_eq {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb : 1 ≤ b) :
    ∃ a ≥ 1, (chebT k).eval a = b := by
  have hge : b ≤ (chebT k).eval b := by
    have h := chebT_le_of_le hk hb
    simpa [chebT_one] using h
  have hs : b ∈ Icc ((chebT k).eval 1) ((chebT k).eval b) := by
    rw [chebT_eval_one]
    exact ⟨hb,hge⟩
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc hb (chebT k).continuous.continuousOn hs
  exact ⟨a,ha.1,heq⟩

lemma envelope_measurable (k : ℕ) (t : ℝ) : Measurable (envelope k t) := by
  unfold envelope
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const ((chebT k).continuous.measurable.comp (by fun_prop))

lemma envelope_integrable {k : ℕ} (hk : 1 ≤ k) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ => w ^ ((k:ℝ)*r)) ν) :
    Integrable (fun w : ℝ => envelope k t w ^ r) ν := by
  let A : ℝ := 2 ^ ((2*(k:ℝ)-1)*r) * (t ^ ((k:ℝ)*r))⁻¹
  have hi : Integrable (fun w : ℝ => 1 + A * w ^ ((k:ℝ)*r)) ν :=
    (integrable_const (1:ℝ)).add (hνi.const_mul A)
  refine hi.mono' ((envelope_measurable k t).pow_const r).aestronglyMeasurable ?_
  filter_upwards [hν0] with w hw
  have hnn : 0 ≤ envelope k t w := le_trans zero_le_one (envelope_ge_one ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn r)]
  by_cases hwt : w ≤ t
  · rw [envelope, if_pos hwt, Real.one_rpow]
    have hA : 0 ≤ A := by dsimp [A]; positivity
    linarith [mul_nonneg hA (Real.rpow_nonneg hw ((k:ℝ)*r))]
  · have hbound := envelope_rpow_le hk ht (lt_of_not_ge hwt) hr
    rw [Real.div_rpow hw ht.le] at hbound
    dsimp [A]
    linarith [show (2:ℝ)^((2*(k:ℝ)-1)*r) * (w^((k:ℝ)*r) / t^((k:ℝ)*r)) =
      (2:ℝ)^((2*(k:ℝ)-1)*r)*(t^((k:ℝ)*r))⁻¹*w^((k:ℝ)*r) by ring]

/-- Fradelizi tail transfer as an actual conditional measure statement.
Input is the precise tail inequality on real sets, not an assumed moment bound. -/
theorem actual_envelope_tail
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {Z : α → ℝ}
    {k : ℕ} (hk : 1 ≤ k) {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hF : ∀ a ≥ 1, μ {x | u * (chebT k).eval a < Z x} ≤
                     ν (Ioi ((1+a)*t/2))) :
    ∀ b > 0, μ {x | b < Z x / u} ≤ ν {w | b < envelope k t w} := by
  intro b hb
  by_cases hb1 : b < 1
  · have huniv : {w : ℝ | b < envelope k t w} = univ := by
      ext w
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact hb1.trans_le (envelope_ge_one ht)
    rw [huniv, measure_univ]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  · obtain ⟨a,ha,heq⟩ := exists_chebT_eval_eq hk (le_of_not_gt hb1)
    have he : {x | b < Z x / u} = {x | u * (chebT k).eval a < Z x} := by
      ext x
      simp only [mem_setOf_eq, heq]
      rw [lt_div_iff₀ hu, mul_comm b u]
    have he' : {w | b < envelope k t w} = Ioi ((1+a)*t/2) := by
      ext w
      rw [← heq]
      exact envelope_gt_iff hk ht ha
    rw [he,he']
    exact hF a ha



lemma scaledMoment_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Z : α → ℝ} {u r : ℝ} (hu : 0 < u)
    (hZ0 : ∀ x, 0 ≤ Z x) (hZi : Integrable (fun x => Z x ^ r) μ) :
    Integrable (fun x => (Z x / u)^r) μ := by
  have heq : (fun x => (Z x/u)^r) = (fun x => Z x ^ r / u ^ r) := by
    ext x
    exact Real.div_rpow (hZ0 x) hu.le r
  rw [heq]
  exact hZi.div_const _

lemma scaledMoment_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {Z : α → ℝ} {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hZ0 : ∀ x, 0 ≤ Z x) :
    (∫ x, (Z x / u)^r ∂μ) = (momentNorm μ Z r / u)^r := by
  have hN : 0 ≤ momentNorm μ Z r := by
    unfold momentNorm
    exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hZ0 x) r) _
  rw [Real.div_rpow hN hu.le, momentNorm_rpow_eq μ hr hZ0]
  simp_rw [Real.div_rpow (hZ0 _) hu.le]
  exact integral_div _ _

/-- Actual higher-degree bound for an arbitrary probability-space random
variable satisfying the named model tail comparison (Fradelizi bridge).
All truncation, moment and quantile arithmetic is proved. -/
theorem actual_higherDegree_interior
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    {k : ℕ} (hk : 2 ≤ k) {r u t : ℝ} (hr : 0 < r) (hu : 0 < u) (ht : 0 < t)
    (hZi : Integrable (fun x => Z x ^ r) μ)
    (hN : 0 < momentNorm μ Z r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ => w ^ ((k:ℝ)*r)) ν)
    (hCDF : ∀ s ≥ 0, ν.real (Iic s) ≤ s)
    (hp : μ.real {x | Z x ≤ u} = ν.real (Iic t))
    (hF : ∀ a ≥ 1, μ {x | u*(chebT k).eval a < Z x} ≤ ν (Ioi ((1+a)*t/2))) :
    μ.real {x | Z x ≤ u} ≤
      C_high k r (∫ w, w ^ ((k:ℝ)*r) ∂ν) * (u / momentNorm μ Z r) ^ (1/(k:ℝ)) := by
  let p := μ.real {x | Z x ≤ u}
  let A : ℝ := (2:ℝ)^((2*(k:ℝ)-1)*r) * (t^((k:ℝ)*r))⁻¹
  have hkr : 0 < (k:ℝ)*r := mul_pos (by exact_mod_cast (show 0 < k by omega)) hr
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have heInt := envelope_integrable (by omega : 1 ≤ k) ht hr ν hν0 hνi
  have hcomp := integral_rpow_le_of_tail hr (hZ.div_const u)
    (envelope_measurable k t)
    (ae_of_all μ (fun x => div_nonneg (hZ0 x) hu.le))
    (ae_of_all ν (fun w => (envelope_ge_one (k:=k) (w:=w) ht).trans' zero_le_one))
    (scaledMoment_integrable hu hZ0 hZi) heInt
    (actual_envelope_tail μ ν (by omega : 1 ≤ k) hu ht hF)
  rw [scaledMoment_eq μ hu hr hZ0] at hcomp
  have hbelow : (∫ w in Iic t, (envelope k t w)^r ∂ν) = p := by
    calc
      _ = ∫ w in Iic t, (1:ℝ) ∂ν := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro w hw
        have hw' : w ≤ t := hw
        simp [envelope, hw']
      _ = p := by
        simp [integral_const, Measure.restrict_apply MeasurableSet.univ, p, hp, measureReal_def]
  have habove : (∫ w in Ioi t, (envelope k t w)^r ∂ν) ≤
      A * (∫ w in Ioi t, w^((k:ℝ)*r) ∂ν) := by
    rw [← integral_const_mul]
    apply integral_mono_ae heInt.integrableOn (hνi.const_mul A).integrableOn
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Ioi (a := t))] with w hw
    have hw' : t < w := hw
    have w0 : 0 ≤ w := (ht.trans hw').le
    have hb := envelope_rpow_le (by omega : 1 ≤ k) ht hw' hr
    rw [Real.div_rpow w0 ht.le] at hb
    dsimp [A]
    linarith [show (2:ℝ)^((2*(k:ℝ)-1)*r) * (w^((k:ℝ)*r)/t^((k:ℝ)*r)) =
      (2:ℝ)^((2*(k:ℝ)-1)*r)*(t^((k:ℝ)*r))⁻¹*w^((k:ℝ)*r) by ring]
  have hsplit := integral_add_compl (s := Iic t) measurableSet_Iic heInt
  rw [compl_Iic, hbelow] at hsplit
  have hNrbound : (momentNorm μ Z r / u)^r ≤ p + A*(∫ w in Ioi t, w^((k:ℝ)*r) ∂ν) := by
    linarith
  have hEbelow := actual_truncated_moment_lower ν hkr hν0 hνi hCDF (t:=t)
  rw [← hp] at hEbelow
  have hEsplit := integral_add_compl (s := Iic t) measurableSet_Iic hνi
  rw [compl_Iic] at hEsplit
  have hEabove : 0 ≤ ∫ w in Ioi t, w^((k:ℝ)*r) ∂ν :=
    integral_nonneg_of_ae ((ae_restrict_of_ae hν0).mono (fun w hw => Real.rpow_nonneg hw _))
  have hmpos : 0 < ∫ w, w^((k:ℝ)*r) ∂ν :=
    (by positivity : 0 < 1/((k:ℝ)*r+1)).trans_le (actual_total_moment_lower ν hkr hν0 hνi hCDF)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [← measureReal_univ_eq_one (μ:=μ)]
    exact measureReal_mono (subset_univ _)
  have hpt : p ≤ t := by simpa [p, hp] using hCDF t ht.le
  exact higherDegree_upper_bound hk hr hu hN hp0 hp1 hpt ht hEbelow hEabove
    hEsplit.symm hmpos hNrbound



lemma momentNorm_le_of_sublevel_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {Z : α → ℝ}
    (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x) {r u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hZi : Integrable (fun x => Z x ^ r) μ)
    (hp : μ.real {x | Z x ≤ u} = 1) : momentNorm μ Z r ≤ u := by
  have hs : MeasurableSet {x | Z x ≤ u} := measurableSet_le hZ measurable_const
  have hc := measureReal_add_measureReal_compl (μ:=μ) hs
  rw [hp, measureReal_univ_eq_one] at hc
  have hcz : μ.real {x | Z x ≤ u}ᶜ = 0 := by linarith
  have hae : ∀ᵐ x ∂μ, Z x ≤ u := by
    rw [ae_iff]
    change μ {x | Z x ≤ u}ᶜ = 0
    have hh : (μ {x | Z x ≤ u}ᶜ).toReal = 0 := hcz
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hh, ENNReal.ofReal_zero]
  have hmon : (∫ x, Z x ^ r ∂μ) ≤ u^r := by
    calc
      _ ≤ ∫ _ : α, u^r ∂μ := integral_mono_ae hZi (integrable_const _)
        (hae.mono fun x hx => Real.rpow_le_rpow (hZ0 x) hx hr.le)
      _ = _ := by simp
  unfold momentNorm
  have hnon : 0 ≤ ∫ x, Z x ^ r ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hZ0 x) _
  calc
    _ ≤ (u^r)^(1/r) := Real.rpow_le_rpow hnon hmon (by positivity)
    _ = u := by rw [← Real.rpow_mul hu.le, show r*(1/r)=1 by field_simp, Real.rpow_one]

/-- Actual probability-space version of the higher-degree estimate, all
sublevel probabilities including 0 and 1. The lone distributional input
is the exact Fradelizi model-tail comparison, for every matching threshold. -/
theorem actual_higherDegree_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    {k : ℕ} (hk : 2 ≤ k) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hZi : Integrable (fun x => Z x ^ r) μ) (hN : 0 < momentNorm μ Z r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ => w ^ ((k:ℝ)*r)) ν)
    (hCDF : ∀ s ≥ 0, ν.real (Iic s) ≤ s)
    (hQuantile : ∀ p : ℝ, 0 < p → p < 1 → ∃ t > 0, ν.real (Iic t) = p)
    (hF : ∀ t > 0, μ.real {x | Z x ≤ u} = ν.real (Iic t) →
      ∀ a ≥ 1, μ {x | u*(chebT k).eval a < Z x} ≤ ν (Ioi ((1+a)*t/2))) :
    μ.real {x | Z x ≤ u} ≤
      C_high k r (∫ w, w ^ ((k:ℝ)*r) ∂ν) * (u / momentNorm μ Z r) ^ (1/(k:ℝ)) := by
  let p := μ.real {x | Z x ≤ u}
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [← measureReal_univ_eq_one (μ:=μ)]
    exact measureReal_mono (subset_univ _)
  have hkr : 0 < (k:ℝ)*r := mul_pos (by exact_mod_cast (show 0 < k by omega)) hr
  have hm : 1/((k:ℝ)*r+1) ≤ ∫ w, w ^ ((k:ℝ)*r) ∂ν :=
    actual_total_moment_lower ν hkr hν0 hνi hCDF
  rcases hp0.eq_or_lt with h0 | h0
  · change p ≤ _
    rw [← h0]
    unfold C_high
    have hmn : 0 ≤ ∫ w, w ^ ((k:ℝ)*r) ∂ν := (by positivity : 0 ≤ 1/((k:ℝ)*r+1)).trans hm
    positivity
  · rcases hp1.eq_or_lt with h1 | h1
    · change p ≤ _
      rw [h1]
      exact higherDegree_boundary_p_one hk hr hu hN
        (momentNorm_le_of_sublevel_one μ hZ hZ0 hr hu hZi h1) hm
    · obtain ⟨t,ht,hp⟩ := hQuantile p h0 h1
      exact actual_higherDegree_interior μ hZ hZ0 hk hr hu ht hZi hN
        ν hν0 hνi hCDF hp.symm (hF t ht hp.symm)

/-- Exponential model receiver, exactly the k>=2 R193 constant. No
placeholder moment, density, probability, threshold or scalar optimization. 
The geometric tail comparison is still an explicit unmet external bridge. -/
theorem actual_higherDegree_exponential
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    {k : ℕ} (hk : 2 ≤ k) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hZi : Integrable (fun x => Z x ^ r) μ) (hN : 0 < momentNorm μ Z r)
    (hF : ∀ t > 0, μ.real {x | Z x ≤ u} = exponentialLaw.real (Iic t) →
      ∀ a ≥ 1, μ {x | u*(chebT k).eval a < Z x} ≤ exponentialLaw (Ioi ((1+a)*t/2))) :
    μ.real {x | Z x ≤ u} ≤ C_high k r (expMoment ((k:ℝ)*r)) *
      (u / momentNorm μ Z r) ^ (1/(k:ℝ)) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkr := mul_pos hkR hr
  rw [← exponentialLaw_moment (show -1 < (k:ℝ)*r by linarith)]
  exact actual_higherDegree_bound μ hZ hZ0 hk hr hu hZi hN exponentialLaw
    (exponentialLaw_supported.mono fun w hw => hw.le)
    (exponentialLaw_moment_integrable (by linarith))
    (fun s hs => exponentialLaw_cdf_le s hs)
    (fun _ hp0 hp1 => exponentialLaw_quantile hp0 hp1) hF

/-- Fixed-n simplex model receiver (actual scalar marginal). -/
theorem actual_higherDegree_simplex
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hZi : Integrable (fun x => Z x ^ r) μ) (hN : 0 < momentNorm μ Z r)
    (hF : ∀ t > 0, μ.real {x | Z x ≤ u} = (simplexLaw n).real (Iic t) →
      ∀ a ≥ 1, μ {x | u*(chebT k).eval a < Z x} ≤ (simplexLaw n) (Ioi ((1+a)*t/2))) :
    μ.real {x | Z x ≤ u} ≤ C_high k r (simplexMoment n ((k:ℝ)*r)) *
      (u / momentNorm μ Z r) ^ (1/(k:ℝ)) := by
  letI := simplexLaw_probability hn
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkr := mul_pos hkR hr
  rw [← simplexLaw_moment hn hkr]
  exact actual_higherDegree_bound μ hZ hZ0 hk hr hu hZi hN (simplexLaw n)
    ((simplexLaw_supported n).mono fun w hw => hw.1.le)
    (simplexLaw_moment_integrable hkr)
    (fun s hs => simplexLaw_cdf_le hn s hs)
    (fun _ hp0 hp1 => simplexLaw_quantile hn hp0 hp1) hF

end R193.Actual
