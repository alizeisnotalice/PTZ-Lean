import R256.ActualOrliczLower

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

theorem orlicz_mesh_log_upper (J : ℕ) (b : ℝ) (hb : 0<b)
    (hlog : 16 ≤ Real.log ((J:ℝ)+1))
    (hlarge : Real.log (Real.log (Real.exp (Real.exp 1)+2*b)+1) ≤ Real.log ((J:ℝ)+1)) :
    orliczL (meshThreshold J/(2*(b * Real.sqrt ((2:ℝ)^J)))) ≤
      2*Real.log ((J:ℝ)+1) := by
  let C := Real.exp (Real.exp 1)+2*b
  let N := (2:ℝ)^J
  let u := meshThreshold J
  have hC : 1<C := by unfold C; linarith [Real.add_one_le_exp (Real.exp 1),Real.exp_pos 1]
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hu : 1 ≤ u := by
    unfold u meshThreshold
    have hs := Real.sqrt_le_sqrt hlog
    rw [show Real.sqrt (16:ℝ)=4 by norm_num] at hs
    linarith
  have hsN : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have hpos : 0 < u/(2*(b * Real.sqrt N)) := by positivity
  have harg : Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N))) ≤ C*N := by
    have hinv : 1/(u/(2*(b*Real.sqrt N))) ≤ 2*b*N := by
      rw [one_div_div]
      apply (div_le_iff₀ (by linarith : 0<u)).mpr
      calc 2*(b*Real.sqrt N) ≤ 2*b*N := by nlinarith
        _ ≤ 2*b*N*u := le_mul_of_one_le_right (by positivity) hu
    unfold C
    nlinarith [Real.exp_pos (Real.exp 1)]
  have hLogarg := Real.log_le_log (show 0 < Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N))) by positivity) harg
  rw [Real.log_mul (ne_of_gt (by linarith : 0<C)) (ne_of_gt (by linarith : 0<N))] at hLogarg
  have hln2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤Real.exp 1 by linarith [Real.add_one_le_exp 1])
    rwa [Real.log_exp] at this
  have hLogN : Real.log N ≤ (J:ℝ) := by
    unfold N
    rw [Real.log_pow]
    nlinarith
  have hLogC := Real.log_nonneg hC.le
  have hbound : Real.log (Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N)))) ≤
      (Real.log C+1)*((J:ℝ)+1) := by nlinarith
  have hlogpos : 0 < Real.log (Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N)))) :=
    lt_trans (Real.exp_pos _) (exp_one_lt_log_arg hpos)
  have hh := Real.log_le_log hlogpos hbound
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  unfold orliczL
  change Real.log (Real.log (Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N))))) ≤ _
  exact hh.trans (by change Real.log (Real.log C+1)+Real.log ((J:ℝ)+1) ≤ _; linarith)

theorem exists_nat_large_log (A : ℝ) :
    ∃ J : ℕ, 200 ≤ J ∧ A ≤ Real.log ((J:ℝ)+1) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (Real.exp A)
  let J := max j 200
  refine ⟨J,le_max_right ..,?_⟩
  rw [← Real.log_exp A]
  apply Real.log_le_log (Real.exp_pos _)
  have hjJ : (j:ℝ)≤J := by exact_mod_cast le_max_left j 200
  linarith

theorem gaussian_orlicz_modular_large (α b : ℝ) (hα : 0≤α) (hα1 : α<1) (hb : 0<b) :
    ∃ J : ℕ, 200≤J ∧ 16≤Real.log ((J:ℝ)+1) ∧
      1 < (meshThreshold J)^2 * ((2:ℝ)^J/2) /
        (2*(b*Real.sqrt ((2:ℝ)^J))^2 *
          (orliczL (meshThreshold J/(2*(b*Real.sqrt ((2:ℝ)^J)))))^α) := by
  let C := Real.exp (Real.exp 1)+2*b
  let K := (128*b^2+1)^(1/(1-α))
  obtain ⟨J,hJ,hJlog⟩ := exists_nat_large_log (max 16 (max (Real.log (Real.log C+1)) K))
  have hlog : 16 ≤ Real.log ((J:ℝ)+1) := (le_max_left ..).trans hJlog
  have hC : Real.log (Real.log C+1) ≤ Real.log ((J:ℝ)+1) :=
    (le_max_left ..).trans ((le_max_right ..).trans hJlog)
  have hK : K ≤ Real.log ((J:ℝ)+1) := (le_max_right ..).trans ((le_max_right ..).trans hJlog)
  let L := Real.log ((J:ℝ)+1)
  let N := (2:ℝ)^J
  let u := meshThreshold J
  let B := b*Real.sqrt N
  let P := orliczL (u/(2*B))
  have hL : 0 < L := by linarith
  have hN : 0 < N := by positivity
  have hu : 0 < u := by unfold u meshThreshold; positivity
  have hB : 0 < B := by unfold B; positivity
  have hP0 : 0 < P := orliczL_pos (by positivity)
  have hP : P ≤ 2*L := orlicz_mesh_log_upper J b hb hlog hC
  have hpow : P^α ≤ 2*L^α := by
    refine (Real.rpow_le_rpow hP0.le hP hα).trans ?_
    rw [Real.mul_rpow (by norm_num) hL.le]
    exact mul_le_mul_of_nonneg_right (by
      calc (2:ℝ)^α ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
        _=2 := Real.rpow_one _) (Real.rpow_nonneg hL.le _)
  have hKpow : 128*b^2+1 ≤ L^(1-α) := by
    have h := Real.rpow_le_rpow (show 0≤K by unfold K; positivity) hK (by linarith : 0≤1-α)
    unfold K at h
    rw [← Real.rpow_mul (by positivity : 0≤128*b^2+1),
      show (1/(1-α))*(1-α)=1 by field_simp [ne_of_gt (show 0<1-α by linarith)],Real.rpow_one] at h
    exact h
  have hLpow : 128*b^2 * L^α < L := by
    have hh : L^(1-α)*L^α=L := by rw [← Real.rpow_add hL,sub_add_cancel,Real.rpow_one]
    have h := mul_lt_mul_of_pos_right (show 128*b^2 < L^(1-α) by linarith) (Real.rpow_pos_of_pos hL α)
    rwa [hh] at h
  have hu2 : u^2 = L/16 := by unfold u meshThreshold L; rw [mul_pow,Real.sq_sqrt (by linarith)]; ring
  have hB2 : B^2 = b^2*N := by unfold B; rw [mul_pow,Real.sq_sqrt hN.le]
  refine ⟨J,hJ,hlog,?_⟩
  change 1 < u^2*(N/2)/(2*B^2*P^α)
  rw [lt_div_iff₀ (mul_pos (by positivity) (Real.rpow_pos_of_pos hP0 _)),one_mul,hu2,hB2]
  have hmul : 2*b^2*N*P^α ≤ 2*b^2*N*(2*L^α) := mul_le_mul_of_nonneg_left hpow (by positivity)
  calc 2*(b^2*N)*P^α = 2*b^2*N*P^α := by ring
    _ ≤ _ := hmul
    _ < _ := by nlinarith [mul_lt_mul_of_pos_right hLpow hN]

theorem ae_variationLux_congr {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {μ : Measure Ω} (Φ : ℝ→ℝ) (m m' : ℕ→Ω→H)
    (h : ∀ k, m k =ᵐ[μ] m' k) :
    (fun x=>variationLux Φ (fun t=>m t x)) =ᵐ[μ] (fun x=>variationLux Φ (fun t=>m' t x)) := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [show (fun t=>m t x) = (fun t=>m' t x) from funext hx]

theorem actual_gaussian_orlicz_failure (α b : ℝ) (hα : 0≤α) (hα1 : α<1) (hb : 0<b) :
    ∃ N : ℕ, 0<N ∧
      (1/2:ℝ≥0∞) ≤ gMeasure N 1 {x | ENNReal.ofReal (b*Real.sqrt (N:ℝ)) ≤
        variationLux (orliczPsiAlpha α)
        (fun t => ((gMeasure N 1)[gPartial N N | gFiltration N t]) x)} := by
  obtain ⟨J,hJ,hlog,hbig⟩ := gaussian_orlicz_modular_large α b hα hα1 hb
  let N : ℕ := 2^J
  let B := b*Real.sqrt (N:ℝ)
  let u := meshThreshold J
  let μ := gMeasure N 1
  have hN : 0<N := by positivity
  have hB : 0<B := by unfold B; positivity
  have hu : 0<u := by unfold u meshThreshold; positivity
  have hcov := gaussian_mesh_half_coverage J hJ hlog
  have hprob : (1/2:ℝ≥0∞) ≤ μ {x | ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>gPartial N t x)} :=
    hcov.trans (measure_mono (by
      intro x hx
      have hcard := ENNReal.toReal_mono (show ((goodLeaves J u x).card : ℝ≥0∞) ≠ ⊤ by simp) hx
      rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat] at hcard
      have hden : 0 < 2*B^2*(orliczL (u/(2*B)))^α :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (orliczL_pos (by positivity)) _)
      have hbig' : 1 < u^2 * ((goodLeaves J u x).card:ℝ)/(2*B^2*(orliczL (u/(2*B)))^α) := by
        have heq : (N:ℝ)=(2:ℝ)^J := by unfold N; push_cast; rfl
        unfold B u at *
        rw [heq] at *
        exact hbig.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)) (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt (orliczL_pos (by unfold meshThreshold; positivity))) _)))
      exact orlicz_mesh_lower_from_count J u α B x hu hα hB hbig'))
  have hae := ae_variationLux_congr (orliczPsiAlpha α)
    (fun t=>μ[gPartial N N|gFiltration N t]) (gPartial N) (g_partial_condExp N 1)
  have heq : {x | ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>μ[gPartial N N|gFiltration N t] x)} =ᵐ[μ]
        {x | ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>gPartial N t x)} := by
    filter_upwards [hae] with x hx
    change (ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>μ[gPartial N N|gFiltration N t] x)) =
        (ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>gPartial N t x))
    rw [hx]
  rw [← measure_congr heq] at hprob
  exact ⟨N,hN,hprob⟩

end R256.Actual
