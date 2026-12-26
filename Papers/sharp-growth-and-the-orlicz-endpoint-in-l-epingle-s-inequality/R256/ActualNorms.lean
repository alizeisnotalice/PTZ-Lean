import R256.ActualOrliczMain

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def positiveStrongNorm (p : ℝ) (μ : Measure Ω) (g : Ω→ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, g x ^ p ∂μ) ^ (1/p)
noncomputable def positiveWeakOne (μ : Measure Ω) (g : Ω→ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ, if 0<t then ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x} else 0

theorem strong_norm_half_event {μ : Measure Ω} {g : Ω → ℝ≥0∞}
    (hg : Measurable g) (p : ℝ) (hp : 1≤p) {A : ℝ≥0∞}
    (h : (1/2:ℝ≥0∞) ≤ μ {x | A≤g x}) :
    (1/2:ℝ≥0∞)*A ≤ positiveStrongNorm p μ g := by
  have hp' : 0 < p := by linarith
  have heq : {x | A≤g x} ⊆ {x | A^p≤(g x)^p} :=
    fun x hx => ENNReal.rpow_le_rpow hx (by linarith)
  have hh := mul_meas_ge_le_lintegral (μ:=μ)
    (hg.pow_const (p:ℝ)) (A^p)
  have hlin : A^p*(1/2:ℝ≥0∞) ≤ ∫⁻ x, g x ^ p ∂μ :=
    (mul_le_mul_left' (h.trans (measure_mono heq)) _).trans hh
  have hpow := ENNReal.rpow_le_rpow hlin (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity), ← ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp [ne_of_gt hp'], ENNReal.rpow_one] at hpow
  have hhalf : (1/2:ℝ≥0∞) ≤ (1/2:ℝ≥0∞)^(1/p) := by
    have hh := ENNReal.rpow_le_rpow_of_exponent_ge (x := (1/2:ℝ≥0∞)) (y := 1) (z := 1/p)
      (by norm_num) ((div_le_one₀ hp').mpr hp)
    simpa only [ENNReal.rpow_one] using hh
  unfold positiveStrongNorm
  rw [mul_comm]
  exact (mul_le_mul_left' hhalf A).trans hpow

theorem weak_norm_half_event {μ : Measure Ω} {g : Ω→ℝ≥0∞} {a : ℝ} (ha : 0<a)
    (h : (1/2:ℝ≥0∞) ≤ μ {x | ENNReal.ofReal a≤g x}) :
    ENNReal.ofReal (a/4) ≤ positiveWeakOne μ g := by
  have hsub : {x | ENNReal.ofReal a≤g x} ⊆ {x | ENNReal.ofReal (a/2)<g x} := by
    intro x hx
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)) hx
  unfold positiveWeakOne
  apply le_iSup_of_le (a/2)
  rw [if_pos (by positivity)]
  have heq : ENNReal.ofReal (a/4) = ENNReal.ofReal (a/2)*(1/2:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_one,← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [heq]
  exact mul_le_mul_left' (h.trans (measure_mono hsub)) _

section ActualFiltration
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

noncomputable def actualConditionalPath (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (f : Ω→H) (x : Ω) (t : ℕ) : H := μ[f | F t] x

theorem measurable_actualVariationR (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (r : ℝ) (f : Ω→H) :
    Measurable (fun x => variationR r (actualConditionalPath μ F f x)) := by
  apply measurable_variationR
  intro t
  exact (stronglyMeasurable_condExp.mono (F.le t)).measurable

theorem measurable_actualVariationLux (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {α : ℝ} (hα : 0≤α) (f : Ω→H) :
    Measurable (fun x => variationLux (orliczPsiAlpha α) (actualConditionalPath μ F f x)) := by
  apply measurable_variationLux_PsiAlpha hα
  intro t
  exact (stronglyMeasurable_condExp.mono (F.le t)).measurable

end ActualFiltration

theorem actual_gaussian_orlicz_norm_failure (α : ℝ) (hα : 0≤α) (hα1 : α<1)
    (p : ℝ) (hp : 1≤p) (K : ℝ≥0∞) (hK : K≠⊤) :
    ∃ N : ℕ, 0<N ∧
      K * eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1) <
        positiveStrongNorm p (gMeasure N 1)
          (fun x=>variationLux (orliczPsiAlpha α) (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) ∧
      K * eLpNorm (gPartial N N) 1 (gMeasure N 1) <
        positiveWeakOne (gMeasure N 1)
          (fun x=>variationLux (orliczPsiAlpha α) (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) := by
  let P := eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)
  let L := eLpNorm id 1 (gaussianReal 0 1)
  have hPfin : P≠⊤ := ne_of_lt (memLp_id_gaussianReal' (μ:=0) (v:=1) _ ENNReal.ofReal_ne_top).2
  have hLfin : L≠⊤ := ne_of_lt (memLp_id_gaussianReal' (μ:=0) (v:=1) _ ENNReal.one_ne_top).2
  let b := 4*((K*P+K*L).toReal+1)
  have hb : 0<b := by unfold b; positivity
  have hfin : K*P+K*L≠⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hK hPfin,ENNReal.mul_ne_top hK hLfin⟩
  have hsmall : K*P+K*L < ENNReal.ofReal (b/4) := by
    rw [show b/4 = (K*P+K*L).toReal+1 by unfold b; ring]
    apply (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    linarith
  obtain ⟨N,hN,hprob⟩ := actual_gaussian_orlicz_failure α b hα hα1 hb
  let μ := gMeasure N 1
  let A := Real.sqrt (N:ℝ)
  let g := fun x => variationLux (orliczPsiAlpha α) (actualConditionalPath μ (gFiltration N) (gPartial N N) x)
  have hA : 0<A := by unfold A; positivity
  have hS := strong_norm_half_event (measurable_actualVariationLux μ (gFiltration N) hα (gPartial N N)) p hp hprob
  have hW := weak_norm_half_event (show 0<b*A by positivity) hprob
  have haux : ENNReal.ofReal A * (K*P+K*L) < ENNReal.ofReal A * ENNReal.ofReal (b/4) :=
    (ENNReal.mul_lt_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr hA)) ENNReal.ofReal_ne_top).mpr hsmall
  have haux' : ENNReal.ofReal A * ENNReal.ofReal (b/4) = ENNReal.ofReal (b*A/4) := by
    rw [← ENNReal.ofReal_mul hA.le]
    congr 1
    ring
  rw [haux'] at haux
  refine ⟨N,hN,?_,?_⟩
  · rw [gaussian_terminal_eLpNorm]
    calc K * (ENNReal.ofReal A*P) ≤ ENNReal.ofReal A*(K*P+K*L) := by rw [← mul_assoc, mul_comm K _,mul_assoc]; gcongr; exact le_self_add
      _ < ENNReal.ofReal (b*A/4) := haux
      _ ≤ (1/2:ℝ≥0∞)*ENNReal.ofReal (b*A) := by
        rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_one,← ENNReal.ofReal_div_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_pos hb hA]
      _ ≤ _ := hS
  · rw [gaussian_terminal_eLpNorm]
    calc K * (ENNReal.ofReal A*L) ≤ ENNReal.ofReal A*(K*P+K*L) := by rw [← mul_assoc, mul_comm K _,mul_assoc]; gcongr; exact le_add_self
      _ < ENNReal.ofReal (b*A/4) := haux
      _ ≤ _ := hW

end R256.Actual
