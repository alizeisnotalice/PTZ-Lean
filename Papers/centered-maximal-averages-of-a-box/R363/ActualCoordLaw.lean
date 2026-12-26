import R363.Overlap
namespace R363
open MeasureTheory Set Real Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
lemma integral_coord_borel_law {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ u, |φ u| ≤ C) :
    ∫ x : ℝ, φ (-Real.log (mFun s r x)) * (hFun s r x / (2 * s)) =
      (1 - pFun s r) * φ 0 +
        pFun s r * ∫ v in Ioi (0 : ℝ), φ v * (2 * Real.exp (-2 * v)) := by
  have hmin_pos : 0 < min s r := lt_min hs hr
  have hsr_sum : |s - r| + 2 * min s r = s + r := by
    rcases le_total s r with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  set a := |s - r| with ha_def
  set c := s + r with hc_def
  have ha_nn : 0 ≤ a := abs_nonneg _
  have hac : a < c := by linarith
  obtain ⟨C, hC⟩ := hφ_bdd
  have hC_nn : 0 ≤ C := (abs_nonneg (φ 0)).trans (hC 0)
  set F : ℝ → ℝ := fun x => φ (-Real.log (mFun s r x)) * (hFun s r x / (2 * s))
  have hF_even : ∀ x, F (-x) = F x := by
    intro x; simp only [F, mFun_even, hFun_even]
  have hF_int : Integrable F := by
    have hdom : Integrable (fun x => C * (hFun s r x / (2 * s))) :=
      ((integrable_hFun hs hr).div_const (2 * s)).const_mul C
    refine hdom.mono' ?_ (ae_of_all _ fun x => ?_)
    · have hm_meas : Measurable (mFun s r) := (continuous_mFun s r).measurable
      have hh_meas : Measurable (hFun s r) := (continuous_hFun s r).measurable
      exact ((hφ_meas.comp (hm_meas.log.neg)).mul (hh_meas.div_const _)).aestronglyMeasurable
    · simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hFun_nonneg hr) (by linarith : (0 : ℝ) ≤ 2 * s))]
      exact mul_le_mul_of_nonneg_right (hC _) (div_nonneg (hFun_nonneg hr) (by linarith : (0 : ℝ) ≤ 2 * s))
  have heven : ∫ x : ℝ, F x = 2 * ∫ x in Ioi (0 : ℝ), F x := by
    rw [← integral_add_compl measurableSet_Ioi hF_int]
    have hcomp : ∫ x in (Ioi (0 : ℝ))ᶜ, F x = ∫ x in Ioi (0 : ℝ), F x := by
      rw [compl_Ioi, show (0 : ℝ) = -0 by ring, ← integral_comp_neg_Ioi]
      simp_rw [hF_even, neg_zero]
    rw [hcomp]; ring
  rw [heven]
  have hsplit : ∫ x in Ioi (0 : ℝ), F x =
      (∫ x in Ioc 0 a, F x) + (∫ x in Ioc a c, F x) := by
    have hzero : ∫ x in Ioi c, F x = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      simp only [F]
      rw [hFun_eq_zero_of_ge hs hr (by rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; exact (mem_Ioi.mp hx).le)]
      simp
    have hIoi : Ioi (0 : ℝ) = Ioc 0 c ∪ Ioi c := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hIoc : Ioc (0 : ℝ) c = Ioc 0 a ∪ Ioc a c := (Ioc_union_Ioc_eq_Ioc ha_nn hac.le).symm
    rw [hIoi, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn,
      hzero, add_zero, hIoc,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hF_int.integrableOn hF_int.integrableOn]
  rw [hsplit, mul_add]
  -- Plateau part: 2 * ∫_{0}^{a} F(x) dx = (1 - p) * φ(0)
  have hplateau : 2 * ∫ x in Ioc 0 a, F x = (1 - pFun s r) * φ 0 := by
    have hcongr : ∀ x ∈ Ioc 0 a, F x = φ 0 * (bFun s r / (2 * s)) := by
      intro x hx
      simp only [F]
      have hm1 : mFun s r x = 1 := mFun_eq_one_of_le hs hr (by rw [abs_of_pos hx.1]; exact hx.2)
      rw [hm1, Real.log_one, neg_zero, hFun_eq_b_mul_m hs hr, hm1, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le ha_nn, sub_zero]
    have h1mp : 1 - pFun s r = a * bFun s r / s := by
      rw [pFun_eq_b_mul_min_div hs hr, bFun_eq_min_div hr]
      rcases le_total s r with h | h
      · rw [ha_def, abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; field_simp [hs.ne', hr.ne']; ring
      · rw [ha_def, abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; field_simp [hs.ne', hr.ne']
    rw [h1mp]; ring
  -- Sloping part: 2 * ∫_{a}^{c} F(x) dx = p * ∫_0^∞ φ(v) * 2 e^{-2v} dv
  have hslope : 2 * ∫ x in Ioc a c, F x =
      pFun s r * ∫ v in Ioi (0 : ℝ), φ v * (2 * Real.exp (-2 * v)) := by
    -- Substitute x = c - 2 * min s r * exp(-v) on v ∈ (0, ∞)
    let g : ℝ → ℝ := fun v => c - 2 * min s r * Real.exp (-v)
    let g' : ℝ → ℝ := fun v => 2 * min s r * Real.exp (-v)
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' v) (Ioi 0) v := by
      intro v _
      have h1 : HasDerivAt (fun v : ℝ => -v) (-1) v := hasDerivAt_neg v
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (Real.exp (-v) * (-1)) v := h1.exp
      have h3 : HasDerivAt (fun v : ℝ => 2 * min s r * Real.exp (-v)) (2 * min s r * (Real.exp (-v) * (-1))) v :=
        h2.const_mul _
      have h4 : HasDerivAt g (0 - 2 * min s r * (Real.exp (-v) * (-1))) v :=
        (hasDerivAt_const v c).sub h3
      convert h4.hasDerivWithinAt using 1
      simp only [g']; ring
    have hinj : InjOn g (Ioi (0 : ℝ)) := by
      intro v1 _ v2 _ heq
      simp only [g] at heq
      have h1 : Real.exp (-v1) = Real.exp (-v2) := by
        have : 2 * min s r * Real.exp (-v1) = 2 * min s r * Real.exp (-v2) := by linarith
        exact mul_left_cancel₀ (by linarith) this
      linarith [Real.exp_injective h1]
    have himg : g '' Ioi (0 : ℝ) = Ioo a c := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        have he_pos : 0 < Real.exp (-v) := Real.exp_pos _
        have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hv])
        exact ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩
      · intro hx
        set u := (c - x) / (2 * min s r)
        have hu_pos : 0 < u := div_pos (by linarith [hx.2]) (by linarith)
        have hu_lt : u < 1 := by
          rw [div_lt_one (by linarith)]
          linarith [hx.1]
        refine ⟨-Real.log u, ?_, ?_⟩
        · simp only [mem_Ioi]; linarith [Real.log_neg hu_pos hu_lt]
        · simp only [g, neg_neg, Real.exp_log hu_pos, u]
          field_simp [hmin_pos.ne']
    have hIoo : ∫ x in Ioc a c, F x = ∫ x in Ioo a c, F x := integral_Ioc_eq_integral_Ioo
    rw [hIoo, ← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj F]
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv_pos : 0 < v := mem_Ioi.mp hv
    have he_pos : 0 < Real.exp (-v) := Real.exp_pos _
    have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgx : isSloping s r (g v) := by
      have hg_pos : 0 < g v := by simp only [g]; nlinarith
      rw [isSloping, abs_of_pos hg_pos]
      exact ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩
    have hmg : mFun s r (g v) = Real.exp (-v) := by
      rw [mFun_eq_slope hs hr hgx]
      have hg_pos : 0 < g v := by simp only [g]; nlinarith
      rw [abs_of_pos hg_pos]
      simp only [g]
      field_simp [hmin_pos.ne']; ring
    have hhg : hFun s r (g v) = bFun s r * Real.exp (-v) := by
      rw [hFun_eq_b_mul_m hs hr, hmg]
    have hg'_pos : 0 < g' v := by simp only [g']; positivity
    simp only [smul_eq_mul, abs_of_pos hg'_pos, F, hmg, hhg, Real.log_exp, neg_neg]
    rw [pFun_eq_b_mul_min_div hs hr]
    have hexp : Real.exp (-v) * Real.exp (-v) = Real.exp (-2 * v) := by
      rw [← Real.exp_add]; ring_nf
    simp only [g']
    calc
      2 * (2 * min s r * Real.exp (-v) * (φ v * (bFun s r * Real.exp (-v) / (2 * s))))
          = bFun s r * min s r / s * (φ v * (2 * (Real.exp (-v) * Real.exp (-v)))) := by ring
      _ = bFun s r * min s r / s * (φ v * (2 * Real.exp (-2 * v))) := by rw [hexp]
  rw [hplateau, hslope]

end
end R363
