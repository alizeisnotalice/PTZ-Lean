import R256.ActualTailMoments

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]

noncomputable def squareSeries : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^(-2:ℝ))
noncomputable def geometricExpSeries (a : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (Real.exp (-a*(n:ℝ)))
noncomputable def lowWindowBound (C c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4/c) * (1 + ENNReal.ofReal C*squareSeries*geometricExpSeries (2*Real.log 2))
noncomputable def highWindowBound (C c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal C * geometricExpSeries (c*Real.log 2/4) * geometricExpSeries (c/2)
noncomputable def actualWindowSecondMomentBound (C c : ℝ) : ℝ≥0∞ :=
  1+2*(ENNReal.ofReal windowPowerConstant*lowWindowBound C c+highWindowBound C c)

theorem actualWindowSecondMomentBound_finite (C c : ℝ) (hc : 0<c) :
    actualWindowSecondMomentBound C c ≠ ⊤ := by
  have hs : squareSeries≠⊤ := by
    unfold squareSeries
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k=>Real.rpow_nonneg (by positivity) _) summable_shifted_inverse_square]
    exact ENNReal.ofReal_ne_top
  have hg (a : ℝ) (ha : 0<a) : geometricExpSeries a ≠ ⊤ := exp_geometric_tsum_finite a ha
  have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold actualWindowSecondMomentBound lowWindowBound highWindowBound
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.one_ne_top,?_⟩
  apply ENNReal.mul_ne_top (by norm_num)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) (hg _ (by positivity))⟩)),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg _ (by positivity))) (hg _ (by positivity))⟩

theorem continuousLux_sq_le_envelope (m : ℝ→H) :
    (continuousLux orliczPsi m)^2 ≤ 1 + 2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x := by
  let W := 2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x
  change _ ≤ 1+W
  by_cases hW : W=⊤
  · simp [hW]
  · have h := actual_continuousLux_unit m hW
    change continuousLux orliczPsi m ≤ ENNReal.ofReal (max 1 (Real.sqrt W.toReal)) at h
    refine (pow_le_pow_left' h 2).trans ?_
    have heq : 1+W = ENNReal.ofReal (1+W.toReal) := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,ENNReal.ofReal_toReal hW]
    rw [← ENNReal.ofReal_pow (by positivity),heq]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 1 (Real.sqrt W.toReal) with hh | hh
    · rw [max_eq_right hh,Real.sq_sqrt ENNReal.toReal_nonneg]; linarith
    · rw [max_eq_left hh]; nlinarith [ENNReal.toReal_nonneg (a:=W)]

set_option maxHeartbeats 2000000 in
/-- Real window L² estimate with only the genuinely probabilistic local exponential
oscillation bound left as an input. No maximal variation bound is assumed. -/
theorem actual_window_second_moment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Ω→ℝ→H) (hm : ∀ t,Measurable (fun ω=>m ω t))
    (hcpath : ∀ ω,ContinuousOn (m ω) (Icc 0 1))
    (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (hTail : ∀ k x, x∈Icc (0:ℝ) 1 → ∀ u : ℝ, 0≤u →
      μ {ω | ENNReal.ofReal u < windowSq (m ω) k x} ≤ ENNReal.ofReal (C*Real.exp (-c*u))) :
    ∫⁻ ω, (continuousLux orliczPsi (m ω))^2 ∂μ ≤ actualWindowSecondMomentBound C c := by
  let ν := volume.restrict (Icc (0:ℝ) 1)
  have νuniv : ν Set.univ = 1 := by
    unfold ν
    rw [Measure.restrict_apply_univ,Real.volume_Icc]; norm_num
  letI : IsProbabilityMeasure ν := ⟨νuniv⟩
  let Z : ℕ→(ℝ×Ω)→ℝ≥0∞ := fun k z => windowSq (m z.2) k z.1
  have hZ (k : ℕ) : Measurable (Z k) := by
    change Measurable ((fun z : Ω×ℝ => windowSq (m z.1) k z.2) ∘ (Prod.swap : ℝ×Ω→Ω×ℝ))
    exact (windowSq_joint_measurable m hm hcpath k).comp measurable_swap
  have hZT (k : ℕ) (u : ℝ) (hu : 0≤u) :
      (ν.prod μ) {z | ENNReal.ofReal u < Z k z} ≤ ENNReal.ofReal (C*Real.exp (-c*u)) := by
    have hmset : MeasurableSet {z | ENNReal.ofReal u < Z k z} := measurableSet_lt measurable_const (hZ k)
    rw [Measure.prod_apply hmset]
    refine (lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      convert hTail k x hx u hu using 1)).trans_eq ?_
    rw [lintegral_const,νuniv,mul_one]
  let Low : (ℝ×Ω)→ℝ≥0∞ := fun z=>lowOrliczEnvelope (m z.2) z.1
  let High : (ℝ×Ω)→ℝ≥0∞ := fun z=>highOrliczEnvelope (m z.2) z.1
  have hLow : Measurable Low := by
    unfold Low lowOrliczEnvelope
    exact Measurable.iSup fun k=> (hZ k).div_const _
  have hHigh : Measurable High := by
    unfold High highOrliczEnvelope
    exact Measurable.iSup fun k=>Measurable.ite (measurableSet_lt measurable_const (hZ k)) (hZ k) measurable_const
  have hlow : ∫⁻ z, Low z ∂ν.prod μ ≤ lowWindowBound C c := by
    have h := low_tail_bound (ν.prod μ) Z hZ C c hC hc hZT
    simpa [Low,Z,lowOrliczEnvelope,lowWindowBound,squareSeries,geometricExpSeries] using h
  have hhigh : ∫⁻ z, High z ∂ν.prod μ ≤ highWindowBound C c := by
    exact high_tail_bound (ν.prod μ) Z hZ C c hC hc hZT
  let Y : (ℝ×Ω)→ℝ≥0∞ := fun z=>ENNReal.ofReal windowPowerConstant*Low z+High z
  have hY : Measurable Y := (measurable_const.mul hLow).add hHigh
  have hYint : ∫⁻ z, Y z ∂ν.prod μ ≤
      ENNReal.ofReal windowPowerConstant*lowWindowBound C c+highWindowBound C c := by
    unfold Y
    rw [lintegral_add_left (measurable_const.mul hLow), lintegral_const_mul _ hLow]
    exact add_le_add (mul_le_mul_left' hlow _) hhigh
  have hpath (ω : Ω) : (continuousLux orliczPsi (m ω))^2 ≤
      1+2*∫⁻ x, Y (x,ω) ∂ν :=
    (continuousLux_sq_le_envelope (m ω)).trans (add_le_add_left (mul_le_mul_left'
      (lintegral_mono (fun x=>actual_orlicz_envelope (m ω) x)) 2) 1)
  refine (lintegral_mono hpath).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  change 1+∫⁻ ω, (2:ℝ≥0∞)*∫⁻ x, (Y ∘ (Prod.swap : Ω×ℝ→ℝ×Ω)) (ω,x) ∂ν ∂μ ≤ _
  rw [lintegral_const_mul _ (hY.comp measurable_swap).lintegral_prod_right']
  rw [← lintegral_prod (μ:=μ) (ν:=ν) (Y ∘ (Prod.swap : Ω×ℝ→ℝ×Ω)) (hY.comp measurable_swap).aemeasurable]
  simp only [Function.comp_apply]
  rw [← lintegral_map (μ:=μ.prod ν) hY measurable_swap,Measure.prod_swap]
  exact add_le_add_left (mul_le_mul_left' hYint _) _

end R256.Actual
