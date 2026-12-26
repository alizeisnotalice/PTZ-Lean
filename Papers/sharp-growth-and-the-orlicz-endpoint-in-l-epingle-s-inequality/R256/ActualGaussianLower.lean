import R256.ActualGaussianTail

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

theorem gaussian_mesh_half_coverage (J : ℕ) (hJ : 200 ≤ J)
    (hlog : 16 ≤ Real.log ((J:ℝ)+1)) :
    (1/2 : ℝ≥0∞) ≤ gMeasure (2^J) 1
      {x | ((2^J : ℕ) : ℝ≥0∞)/2 ≤ ((goodLeaves J (meshThreshold J) x).card : ℝ≥0∞)} := by
  classical
  let μ := gMeasure (2^J) 1
  let N : ℝ≥0∞ := (2^J : ℕ)
  let u := meshThreshold J
  let B := {x | N/2 ≤ badCount J u x}
  have hu : 0 ≤ u := by unfold u meshThreshold; positivity
  have hBound := (badCount_integral_bound J u hu).trans
    (mul_le_mul_left' (gaussian_mesh_allbad_small J hJ hlog) N)
  have hm := mul_meas_ge_le_lintegral (μ := μ) (measurable_badCount J u) (N/2)
  have hmul : N/2 * μ B ≤ N*(1/4:ℝ≥0∞) := hm.trans hBound
  have hNpos : N ≠ 0 := by unfold N; positivity
  have hNfinite : N ≠ ⊤ := by unfold N; simp
  have hm' : N * ((2:ℝ≥0∞)⁻¹ * μ B) ≤ N*((2:ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹) := by
    have h4 : (4:ℝ≥0∞)⁻¹=(2:ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (by left; norm_num) (by right; norm_num)]
      norm_num
    simpa only [div_eq_mul_inv,mul_assoc,one_mul,h4] using hmul
  have hsmall := (ENNReal.mul_le_mul_left hNpos hNfinite).mp hm'
  have hB : μ B ≤ (1/2:ℝ≥0∞) := by
    apply (ENNReal.mul_le_mul_left (show (2:ℝ≥0∞)⁻¹ ≠ 0 by norm_num)
      (show (2:ℝ≥0∞)⁻¹ ≠ ⊤ by norm_num)).mp
    simpa [one_div] using hsmall
  have hBmeas : MeasurableSet B := measurableSet_le measurable_const (measurable_badCount J u)
  have hBcomp : (1/2:ℝ≥0∞) ≤ μ Bᶜ := by
    rw [measure_compl hBmeas (ne_of_lt (measure_lt_top μ _)),measure_univ]
    exact (by simpa using tsub_le_tsub_left hB (1:ℝ≥0∞))
  refine hBcomp.trans (measure_mono ?_)
  intro x hx
  have hx' : badCount J u x < N/2 := lt_of_not_ge hx
  have heq := badCount_add_good J u x
  change N/2 ≤ ((goodLeaves J u x).card : ℝ≥0∞)
  by_contra! hh
  have h := ENNReal.add_lt_add hx' hh
  rw [heq] at h
  have halg : N/2+N/2=N := by
    have he : (2:ℝ≥0∞)⁻¹+(2:ℝ≥0∞)⁻¹=1 := by
      rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [div_eq_mul_inv, ← mul_add,he,mul_one]
  change N < N/2 + N/2 at h
  rw [halg] at h
  exact (lt_irrefl N) h

theorem mesh_power_factor (J : ℕ) (r : ℝ) (hr : 2 ≤ r) (hJ : 1 ≤ J)
    (hbudget : (J:ℝ)*(r-2) ≤ 1) :
    Real.sqrt ((2:ℝ)^J)/2 ≤ (((2:ℝ)^J)/2)^(1/r) := by
  have hJreal : (1:ℝ)≤J := by exact_mod_cast hJ
  have hr0 : 0 < r := by linarith
  have hpow : (2:ℝ)^J = (2:ℝ)^((J:ℝ)) := (Real.rpow_natCast ..).symm
  rw [hpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  have hsub (a : ℝ) : (2:ℝ)^a/2 = (2:ℝ)^(a-1) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
  rw [hsub,hsub, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh : (J:ℝ)/2-1 ≤ ((J:ℝ)-1)/r := (le_div_iff₀ hr0).mpr (by nlinarith)
  convert hh using 1 <;> ring

theorem gaussian_mesh_growth_prob (J : ℕ) (r : ℝ) (hr : 2 ≤ r)
    (hJ : 200 ≤ J) (hlog : 16 ≤ Real.log ((J:ℝ)+1))
    (hbudget : (J:ℝ)*(r-2) ≤ 1) :
    (1/2:ℝ≥0∞) ≤ gMeasure (2^J) 1
      {x | ENNReal.ofReal (meshThreshold J*Real.sqrt ((2:ℝ)^J)/2) ≤
       variationR r (fun t => gPartial (2^J) t x)} := by
  refine (gaussian_mesh_half_coverage J hJ hlog).trans (measure_mono ?_)
  intro x hx
  have hN : (((2:ℕ)^J : ℝ≥0∞)/2) ≠ ⊤ := by simp; finiteness
  have hcard := ENNReal.toReal_mono (show ((goodLeaves J (meshThreshold J) x).card : ℝ≥0∞) ≠ ⊤ by simp) hx
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat] at hcard
  have hu : 0 ≤ meshThreshold J := by unfold meshThreshold; positivity
  have hpow := Real.rpow_le_rpow (show (0:ℝ) ≤ (2:ℝ)^J/2 by positivity) hcard (by positivity : 0 ≤ 1/r)
  have hfactor := mesh_power_factor J r hr (by omega) hbudget
  have hlo := lower_variation_from_goodCount J (meshThreshold J) r x hu hr
  apply le_trans _ hlo
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hfactor.trans hpow) hu

end R256.Actual
