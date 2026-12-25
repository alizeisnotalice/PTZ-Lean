import R363.DerivativeBound

/-!
# R363 — Main Theorem: Centered Maximal Averages of a Box

Proves Theorem 1.1 (`weak_type_one_one`, `sharpness_of_weak_type`, `theorem_main`):
- For every `λ > 0`, `λ * |{x : M(x) > λ}| ≤ |Q|`.
- If every `r_i(l) → 0` as `l → -∞`, then `⨆_{λ > 0} λ * |{x : M(x) > λ}| = |Q|`.

Also constructs the two concrete families highlighted in Section 1:
- `cubeChain`: `r_i(l) = exp l`,
- `anisotropicChain`: `r_i(l) = c_i * exp (α_i * l)` with `c_i, α_i > 0`.
-/

namespace R363

open MeasureTheory Set Real Filter Topology

noncomputable section

/-- The `h → 0⁺` limit `(exp h - 1) / h → 1`. -/
lemma tendsto_exp_sub_one_div_zero :
    Tendsto (fun h : ℝ => (Real.exp h - 1) / h) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  have hd : HasDerivAt Real.exp 1 0 := by simpa [Real.exp_zero] using Real.hasDerivAt_exp 0
  have hs := hd.tendsto_slope_zero_right
  refine hs.congr fun h => ?_
  simp [smul_eq_mul, div_eq_inv_mul, Real.exp_zero]

/-- **Theorem 1.1 (Upper bound)**: For every `λ > 0`,
`λ * |{x | M(x) > λ}| ≤ |Q|`. -/
theorem weak_type_one_one {d : ℕ} (C : BoxChain d)
    (hband : PointwiseBandHyp C) (hocc : OccupationBandHyp C)
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * volume {x : Fin d → ℝ | lam < maximalAvg C x} ≤
      ENNReal.ofReal (boxVol C) := by
  -- For λ ≥ 1, the level set is empty since M(x) ≤ 1 everywhere.
  by_cases hge : 1 ≤ lam
  · have hempty : {x : Fin d → ℝ | lam < maximalAvg C x} = ∅ := by
      ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (maximalAvg_le_one C x).trans hge
    rw [hempty, measure_empty, mul_zero]
    exact zero_le _
  push_neg at hge
  -- For 0 < λ < 1, set L = -log λ, so exp(-L) = λ.
  set L : ℝ := -Real.log lam with hL_def
  have hexpL : Real.exp (-L) = lam := by
    rw [hL_def, neg_neg, Real.exp_log hlam]
  have hQpos : 0 < boxVol C := boxVol_pos C
  -- For every h > 0, prove λ * |{M > λ}| ≤ |Q| * ((exp h - 1) / h).
  have hstep : ∀ h : ℝ, 0 < h →
      ENNReal.ofReal lam * volume {x : Fin d → ℝ | lam < maximalAvg C x} ≤
        ENNReal.ofReal (boxVol C * ((Real.exp h - 1) / h)) := by
    intro h hh
    set E : Set (Fin d → ℝ) := {x | lam < maximalAvg C x}
    have hE_meas : MeasurableSet E := by
      have hopen : IsOpen E := by
        rw [isOpen_iff_forall_mem_open]
        intro x hx
        have hlt : ∃ l : ℝ, lam < avgFun C l x := (lt_ciSup_iff (avgFun_bddAbove C x)).mp hx
        obtain ⟨l, hl⟩ := hlt
        refine ⟨{y | lam < avgFun C l y}, ?_, ?_, hl⟩
        · intro y hy
          exact hy.trans_le (le_ciSup (avgFun_bddAbove C y) l)
        · have hcont : Continuous (fun y : Fin d → ℝ => avgFun C l y) := by
            unfold avgFun
            exact continuous_finset_prod _ fun i _ =>
              (continuous_hFun (C.s i) (C.r i l)).comp (continuous_apply i)
          exact isOpen_lt continuous_const hcont
      exact hopen.measurableSet
    -- Pointwise inequality multiplied by λ / |Q|
    have hpt : ∀ x : Fin d → ℝ,
        E.indicator (fun _ => ENNReal.ofReal (h * (lam / boxVol C))) x ≤
          ∫⁻ l : ℝ,
            ENNReal.ofReal (if L < negLogAvg C l x ∧ negLogAvg C l x < L + h ∧ 0 < avgFun C l x
              then VFun C l x * Real.exp (negLogAvg C l x - L) * (avgFun C l x / boxVol C)
              else 0) := by
      intro x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
        have hftc := hband.band_ftc L h hh x (by rwa [hexpL])
        have hmul := mul_le_mul_left' hftc (ENNReal.ofReal (lam / boxVol C))
        have hlhs_eq : ENNReal.ofReal (lam / boxVol C) * ENNReal.ofReal h =
            ENNReal.ofReal (h * (lam / boxVol C)) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hlam.le hQpos.le), mul_comm]
        rw [hlhs_eq] at hmul
        refine hmul.trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun l => ?_
        by_cases hcond : L < negLogAvg C l x ∧ negLogAvg C l x < L + h ∧ 0 < avgFun C l x
        · simp only [if_pos hcond]
          rw [← ENNReal.ofReal_mul (div_nonneg hlam.le hQpos.le)]
          apply ENNReal.ofReal_le_ofReal
          have hexp_eq := exp_negLogAvg_mul_avgFun C l x (L := L) hcond.2.2
          rw [hexpL] at hexp_eq
          have : lam / boxVol C * VFun C l x =
              VFun C l x * Real.exp (negLogAvg C l x - L) * (avgFun C l x / boxVol C) := by
            calc lam / boxVol C * VFun C l x
                = VFun C l x * (lam / boxVol C) := by ring
              _ = VFun C l x * (Real.exp (negLogAvg C l x - L) * avgFun C l x / boxVol C) := by rw [hexp_eq]
              _ = VFun C l x * Real.exp (negLogAvg C l x - L) * (avgFun C l x / boxVol C) := by ring
          exact this.le
        · simp [if_neg hcond]
      · rw [indicator_of_notMem hx]
        exact zero_le _
    -- Integrate over x ∈ ℝ^d
    have hint := lintegral_mono (μ := volume) hpt
    rw [lintegral_indicator_const hE_meas] at hint
    have hfin := hint.trans (hocc.band_bound L h hh)
    -- Rewrite LHS: ofReal (h * (lam / boxVol C)) * volume E ≤ ofReal (exp h - 1)
    have hcoeff_pos : 0 < h / boxVol C := div_pos hh hQpos
    have hrewrite : ENNReal.ofReal (h * (lam / boxVol C)) =
        ENNReal.ofReal (h / boxVol C) * ENNReal.ofReal lam := by
      rw [← ENNReal.ofReal_mul hcoeff_pos.le]; congr 1; ring
    rw [hrewrite, mul_assoc] at hfin
    -- Multiply both sides by ofReal (boxVol C / h)
    have hinv := mul_le_mul_left' hfin (ENNReal.ofReal (boxVol C / h))
    have hcancel : ENNReal.ofReal (boxVol C / h) * ENNReal.ofReal (h / boxVol C) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg hQpos.le hh.le)]
      have : boxVol C / h * (h / boxVol C) = 1 := by field_simp [hh.ne', hQpos.ne']
      rw [this, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul] at hinv
    refine hinv.trans ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hQpos.le hh.le)]
    apply ENNReal.ofReal_le_ofReal
    have : boxVol C / h * (Real.exp h - 1) = boxVol C * ((Real.exp h - 1) / h) := by ring
    exact this.le
  -- Send h → 0⁺
  have hlim : Tendsto (fun h : ℝ => ENNReal.ofReal (boxVol C * ((Real.exp h - 1) / h)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (ENNReal.ofReal (boxVol C))) := by
    have h1 : Tendsto (fun h : ℝ => boxVol C * ((Real.exp h - 1) / h))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (boxVol C * 1)) :=
      tendsto_exp_sub_one_div_zero.const_mul (boxVol C)
    rw [mul_one] at h1
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  exact ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hstep h (mem_Ioi.mp hh))

/-- Open interior of the box `Q = ∏ i, (-s_i, s_i)`. -/
def interiorBox {d : ℕ} (C : BoxChain d) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Ioo (-C.s i) (C.s i)

/-- The Lebesgue measure of `interiorBox C` equals `|Q|`. -/
lemma volume_interiorBox {d : ℕ} (C : BoxChain d) :
    volume (interiorBox C) = ENNReal.ofReal (boxVol C) := by
  unfold interiorBox boxVol
  rw [volume_pi_pi]
  have hprod : ∏ i : Fin d, volume (Ioo (-C.s i) (C.s i)) =
      ∏ i : Fin d, ENNReal.ofReal (2 * C.s i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.volume_Ioo]
    congr 1; ring
  rw [hprod, ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [C.hs_pos i])]

/-- If every `r_i(l) → 0` as `l → -∞`, then every interior point of `Q` satisfies `M(x) = 1`. -/
lemma maximalAvg_eq_one_of_mem_interior {d : ℕ} (C : BoxChain d)
    (hshrink : ∀ i, Tendsto (C.r i) atBot (𝓝 0))
    {x : Fin d → ℝ} (hx : x ∈ interiorBox C) :
    maximalAvg C x = 1 := by
  apply le_antisymm (maximalAvg_le_one C x)
  -- For each coordinate i, eventually r_i(l) ≤ s_i - |x_i|
  have hev : ∀ i : Fin d, ∀ᶠ l in atBot, C.r i l ≤ C.s i - |x i| := by
    intro i
    have hxi : |x i| < C.s i := abs_lt.mpr (hx i (mem_univ i))
    have hpos : 0 < C.s i - |x i| := by linarith
    exact (hshrink i).eventually (ge_mem_nhds hpos)
  have hall : ∀ᶠ l in atBot, ∀ i : Fin d, C.r i l ≤ C.s i - |x i| :=
    Filter.eventually_all.mpr hev
  obtain ⟨l₀, hl₀⟩ := hall.exists
  have havg : avgFun C l₀ x = 1 := by
    unfold avgFun
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 : C.r i l₀ ≤ C.s i - |x i| := hl₀ i
    have hsr : C.r i l₀ ≤ C.s i := by linarith [abs_nonneg (x i)]
    have hplat : |x i| ≤ |C.s i - C.r i l₀| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
      linarith
    rw [hFun_eq_b_mul_m (C.hs_pos i) (C.hr_pos i l₀),
      mFun_eq_one_of_le (C.hs_pos i) (C.hr_pos i l₀) hplat, mul_one]
    unfold bFun
    rw [min_eq_left ((one_le_div (C.hr_pos i l₀)).mpr hsr)]
  rw [← havg]
  exact le_ciSup (avgFun_bddAbove C x) l₀

/-- **Theorem 1.1 (Sharpness)**: If every `r_i(l) → 0` as `l → -∞`, then
`⨆_{λ > 0} λ * |{x | M(x) > λ}| = |Q|`. -/
theorem sharpness_of_weak_type {d : ℕ} (C : BoxChain d)
    (hband : PointwiseBandHyp C) (hocc : OccupationBandHyp C)
    (hshrink : ∀ i, Tendsto (C.r i) atBot (𝓝 0)) :
    (⨆ lam : {t : ℝ // 0 < t}, ENNReal.ofReal lam.1 * volume {x : Fin d → ℝ | lam.1 < maximalAvg C x}) =
      ENNReal.ofReal (boxVol C) := by
  apply le_antisymm
  · exact iSup_le fun lam => weak_type_one_one C hband hocc lam.2
  · -- For every 0 < λ < 1, interiorBox C ⊆ {M > λ}, so λ * |Q| ≤ LHS.
    have hge_lam : ∀ t : ℝ, 0 < t → t < 1 →
        ENNReal.ofReal (t * boxVol C) ≤
          ⨆ lam : {t : ℝ // 0 < t}, ENNReal.ofReal lam.1 * volume {x : Fin d → ℝ | lam.1 < maximalAvg C x} := by
      intro t ht0 ht1
      have hsub : interiorBox C ⊆ {x : Fin d → ℝ | t < maximalAvg C x} := by
        intro x hx
        simp only [mem_setOf_eq]
        rw [maximalAvg_eq_one_of_mem_interior C hshrink hx]
        exact ht1
      calc ENNReal.ofReal (t * boxVol C)
          = ENNReal.ofReal t * ENNReal.ofReal (boxVol C) := ENNReal.ofReal_mul ht0.le
        _ = ENNReal.ofReal t * volume (interiorBox C) := by rw [volume_interiorBox]
        _ ≤ ENNReal.ofReal t * volume {x : Fin d → ℝ | t < maximalAvg C x} :=
            mul_le_mul_left' (measure_mono hsub) _
        _ ≤ ⨆ lam : {t : ℝ // 0 < t}, ENNReal.ofReal lam.1 * volume {x : Fin d → ℝ | lam.1 < maximalAvg C x} :=
            le_iSup (fun lam : {t : ℝ // 0 < t} =>
              ENNReal.ofReal lam.1 * volume {x : Fin d → ℝ | lam.1 < maximalAvg C x}) ⟨t, ht0⟩
    have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (t * boxVol C))
        (nhdsWithin 1 (Iio 1)) (𝓝 (ENNReal.ofReal (boxVol C))) := by
      have h1 : Tendsto (fun t : ℝ => t * boxVol C)
          (nhdsWithin 1 (Iio 1)) (𝓝 (1 * boxVol C)) :=
        ((continuous_id.mul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rw [one_mul] at h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    exact le_of_tendsto hlim (by
      have h0 : ∀ᶠ t : ℝ in nhdsWithin 1 (Iio 1), 0 < t :=
        nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
      filter_upwards [h0, self_mem_nhdsWithin] with t ht0 ht1
      exact hge_lam t ht0 (mem_Iio.mp ht1))

/-- **Theorem 1.1** (complete statement combining upper bound and sharpness). -/
theorem theorem_main {d : ℕ} (C : BoxChain d)
    (hband : PointwiseBandHyp C) (hocc : OccupationBandHyp C) :
    (∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * volume {x : Fin d → ℝ | lam < maximalAvg C x} ≤
        ENNReal.ofReal (boxVol C)) ∧
    ((∀ i, Tendsto (C.r i) atBot (𝓝 0)) →
      (⨆ lam : {t : ℝ // 0 < t}, ENNReal.ofReal lam.1 * volume {x : Fin d → ℝ | lam.1 < maximalAvg C x}) =
        ENNReal.ofReal (boxVol C)) :=
  ⟨fun _ hlam => weak_type_one_one C hband hocc hlam,
   fun hshrink => sharpness_of_weak_type C hband hocc hshrink⟩

/-- Example 1 (Section 1): Centered cubes `r_i(l) = exp(l)` (for `d ≥ 1`). -/
def cubeChain (d : ℕ) (hd : 0 < d) (s : Fin d → ℝ) (hs : ∀ i, 0 < s i) : BoxChain d where
  s := s
  hs_pos := hs
  r := fun _ l => Real.exp l
  hr_pos := fun _ l => Real.exp_pos l
  hr_mono := fun _ _ _ h => Real.exp_le_exp.mpr h
  hr_cont := fun _ => Real.continuous_exp
  hr_unbounded := ⟨⟨0, hd⟩, Real.tendsto_exp_atTop⟩
  a := fun _ _ => 1
  ha_nonneg := fun _ _ => zero_le_one
  ha_meas := fun _ => measurable_const

lemma cubeChain_shrink (d : ℕ) (hd : 0 < d) (s : Fin d → ℝ) (hs : ∀ i, 0 < s i) :
    ∀ i, Tendsto ((cubeChain d hd s hs).r i) atBot (𝓝 0) :=
  fun _ => Real.tendsto_exp_atBot

/-- Example 2 (Section 1): Anisotropic dilations `r_i(l) = c_i * exp(α_i * l)` with `c_i, α_i > 0`. -/
def anisotropicChain (d : ℕ) (hd : 0 < d) (s c α : Fin d → ℝ)
    (hs : ∀ i, 0 < s i) (hc : ∀ i, 0 < c i) (hα : ∀ i, 0 < α i) : BoxChain d where
  s := s
  hs_pos := hs
  r := fun i l => c i * Real.exp (α i * l)
  hr_pos := fun i l => mul_pos (hc i) (Real.exp_pos _)
  hr_mono := fun i _ _ h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (hα i).le)) (hc i).le
  hr_cont := fun i => continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  hr_unbounded := ⟨⟨0, hd⟩, (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (hα ⟨0, hd⟩))).const_mul_atTop (hc ⟨0, hd⟩)⟩
  a := fun i _ => α i
  ha_nonneg := fun i _ => (hα i).le
  ha_meas := fun _ => measurable_const

lemma anisotropicChain_shrink (d : ℕ) (hd : 0 < d) (s c α : Fin d → ℝ)
    (hs : ∀ i, 0 < s i) (hc : ∀ i, 0 < c i) (hα : ∀ i, 0 < α i) :
    ∀ i, Tendsto ((anisotropicChain d hd s c α hs hc hα).r i) atBot (𝓝 0) := by
  intro i
  have h1 : Tendsto (fun l : ℝ => α i * l) atBot atBot :=
    tendsto_id.const_mul_atBot (hα i)
  have h2 : Tendsto (fun l : ℝ => Real.exp (α i * l)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  simpa using h2.const_mul (c i)

end

end R363
