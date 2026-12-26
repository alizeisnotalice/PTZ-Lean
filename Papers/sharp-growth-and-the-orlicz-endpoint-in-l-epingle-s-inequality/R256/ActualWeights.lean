import R256.ActualEndpointGrowth

/-! Extended nonnegative conditional expectations via real bounded truncations.
This avoids the convention that ordinary Bochner conditional expectation is zero
for a nonintegrable function; weights need not be globally integrable. -/
namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

noncomputable def truncWeight (w : Ω→ℝ≥0∞) (n : ℕ) (x : Ω) : ℝ :=
  (min (w x) n).toReal

noncomputable def positiveCondExp (μ : Measure Ω) (m : MeasurableSpace Ω)
    (w : Ω→ℝ≥0∞) (x : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (μ[truncWeight w n|m] x)

theorem truncWeight_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (w : Ω→ℝ≥0∞)
    (hw : Measurable w) (n : ℕ) : Integrable (truncWeight w n) μ := by
  apply Integrable.mono' (integrable_const (n:ℝ))
    (ENNReal.measurable_toReal.comp (hw.min measurable_const)).aestronglyMeasurable
  filter_upwards [] with x
  change ‖(min (w x) (n:ℝ≥0∞)).toReal‖≤(n:ℝ)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have h := ENNReal.toReal_mono (show (n:ℝ≥0∞)≠⊤ by simp)
    (min_le_right (w x) (n:ℝ≥0∞))
  simpa using h

theorem truncWeight_mono (w : Ω→ℝ≥0∞) (n : ℕ) (x : Ω) :
    truncWeight w n x ≤ truncWeight w (n+1) x := by
  apply ENNReal.toReal_mono
  · exact ne_of_lt ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top (n+1)))
  · exact min_le_min le_rfl (by exact_mod_cast Nat.le_succ n)

theorem measurable_positiveCondExp (μ : Measure Ω) (m : MeasurableSpace Ω)
    (w : Ω→ℝ≥0∞) : Measurable[m] (@positiveCondExp Ω m0 μ m w) := by
  apply Measurable.iSup
  intro n
  exact ENNReal.measurable_ofReal.comp stronglyMeasurable_condExp.measurable

theorem truncWeight_sup (w : ℝ≥0∞) :
    (⨆ n : ℕ, ENNReal.ofReal ((min w n).toReal)) = w := by
  have hm (n : ℕ) : ENNReal.ofReal ((min w n).toReal) = min w n :=
    ENNReal.ofReal_toReal (ne_of_lt ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)))
  simp_rw [hm]
  apply le_antisymm (iSup_le (fun n=>min_le_left _ _))
  by_contra! h
  have htop : (⨆ n : ℕ, min w n) < ⊤ := h.trans_le le_top
  have hnat : (⨆ n : ℕ, min w n) < ⨆ n : ℕ, (n:ℝ≥0∞) := by rwa [ENNReal.iSup_natCast]
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hnat
  exact not_lt_of_ge (le_iSup (fun n:ℕ=>min w n) n) (lt_min h hn)

theorem positiveCondExp_setLIntegral (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) (w : Ω→ℝ≥0∞) (hw : Measurable[m0] w)
    (s : Set Ω) (hs : MeasurableSet[m] s) :
    ∫⁻ x in s, @positiveCondExp Ω m0 μ m w x ∂μ = ∫⁻ x in s, w x ∂μ := by
  letI : MeasurableSpace Ω := m0
  let g : ℕ → Ω→ℝ := truncWeight w
  have hgi (n : ℕ) := truncWeight_integrable μ w hw n
  have hgn (n : ℕ) : 0 ≤ᵐ[μ] g n := ae_of_all _ (fun x=>ENNReal.toReal_nonneg)
  have hgm (n : ℕ) : μ[g n|m] ≤ᵐ[μ] μ[g (n+1)|m] :=
    condExp_mono (hgi n) (hgi (n+1)) (ae_of_all _ (truncWeight_mono w n))
  have hmeas (n : ℕ) : Measurable (fun x=>ENNReal.ofReal (μ[g n|m] x)) :=
    ENNReal.measurable_ofReal.comp (stronglyMeasurable_condExp.mono hm).measurable
  unfold positiveCondExp
  rw [lintegral_iSup_ae (f:=fun n x=>ENNReal.ofReal (μ[g n|m] x)) hmeas
    (fun n => ae_restrict_of_ae ((hgm n).mono fun x hx=>ENNReal.ofReal_le_ofReal hx))]
  have hEq (n : ℕ) :
      ∫⁻ x in s, ENNReal.ofReal (μ[g n|m] x) ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (g n x) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (hgn n))),
      ← ofReal_integral_eq_lintegral_ofReal (hgi n).integrableOn (ae_restrict_of_ae (hgn n)),
      setIntegral_condExp hm (hgi n) hs]
  simp_rw [hEq]
  rw [← lintegral_iSup_ae (f:=fun n x=>ENNReal.ofReal (g n x))
    (fun n=>ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.comp (hw.min measurable_const)))
    (fun n=>ae_of_all _ (fun x=>ENNReal.ofReal_le_ofReal (truncWeight_mono w n x)))]
  exact congrArg (fun f=>∫⁻ x in s, f x ∂μ) (funext fun x=>truncWeight_sup (w x))

noncomputable def dualWeight (p : ℝ) (w : Ω→ℝ≥0∞) : Ω→ℝ≥0∞ :=
  fun x=>w x ^ (-(1/(p-1)))

noncomputable def actualAp (p : ℝ) (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (w : Ω→ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t, essSup (fun x=>positiveCondExp μ (F t) w x *
    (positiveCondExp μ (F t) (dualWeight p w) x)^(p-1)) μ

noncomputable def weightMeasure (μ : Measure Ω) (w : Ω→ℝ≥0∞) : Measure Ω := μ.withDensity w

theorem positiveCondExp_one (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) :
    @positiveCondExp Ω m0 μ m (fun _ => 1) = fun _ => 1 := by
  letI : MeasurableSpace Ω := m0
  funext x
  unfold positiveCondExp truncWeight
  simp_rw [condExp_const hm]
  exact truncWeight_sup 1

theorem actualAp_one (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) :
    actualAp p μ F (fun _ => 1) = 1 := by
  unfold actualAp dualWeight
  simp only [ENNReal.one_rpow,positiveCondExp_one μ (F.le _),mul_one,essSup_const _ (IsProbabilityMeasure.ne_zero μ)]
  simp

end R256.Actual
