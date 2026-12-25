import R411.FacetScaledKernel
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def facetDirection {d : ℕ} (y z : DVec d) : DVec (d+1) :=
  (‖actualChartDirection y‖/‖actualChartDirection z‖)•actualChartDirection z

lemma facetDirection_norm {d : ℕ} (y z : DVec d) :
    ‖facetDirection y z‖=‖actualChartDirection y‖ := by
  unfold facetDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (actualChartDirection_nonzero z))]

lemma facetDirection_nonzero {d : ℕ} (y z : DVec d) : facetDirection y z≠0 := by
  rw [← norm_ne_zero_iff,facetDirection_norm]
  exact norm_ne_zero_iff.mpr (actualChartDirection_nonzero y)

lemma facetChart_norm_ge_one {d : ℕ} (y : DVec d) : 1≤‖actualChartDirection y‖ := by
  have H : ‖actualChartDirection y‖^2=1+‖y‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp [actualChartDirection]
  nlinarith [norm_nonneg (actualChartDirection y),sq_nonneg ‖y‖]

lemma facetChart_distance {d : ℕ} (y z : DVec d) :
    ‖actualChartDirection y-actualChartDirection z‖=‖y-z‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Fin.sum_univ_succ]
  simp [actualChartDirection]

lemma facetDirection_displacement {d : ℕ} (y z : DVec d) :
    ‖actualChartDirection y-facetDirection y z‖≤ 2*min 1 ‖y-z‖*‖actualChartDirection y‖ := by
  let v := actualChartDirection y
  let w := actualChartDirection z
  let wp := facetDirection y z
  have hv : 1≤‖v‖ := facetChart_norm_ge_one y
  have hw : 0<‖w‖ := norm_pos_iff.mpr (actualChartDirection_nonzero z)
  have Hwp : ‖wp‖=‖v‖ := facetDirection_norm y z
  change ‖v-wp‖≤_
  by_cases h : 1≤‖y-z‖
  · rw [min_eq_left h]
    linarith [norm_sub_le v wp]
  · have h' : ‖y-z‖≤1 := le_of_not_ge h
    rw [min_eq_right h']
    have H : ‖w-wp‖=|‖w‖-‖v‖| := by
      change ‖w-(‖v‖/‖w‖)•w‖=_
      have HH : w-(‖v‖/‖w‖)•w=(1-‖v‖/‖w‖)•w := by rw [sub_smul,one_smul]
      rw [HH,norm_smul,Real.norm_eq_abs,← abs_of_pos hw,← abs_mul]
      congr 1
      field_simp [hw.ne']
    calc
      ‖v-wp‖ ≤ ‖v-w‖+‖w-wp‖ := by simpa using norm_add_le (v-w) (w-wp)
      _ ≤ 2*‖v-w‖ := by rw [H]; linarith [abs_norm_sub_norm_le w v,norm_sub_rev w v]
      _ = 2*‖y-z‖ := by rw [facetChart_distance]
      _ ≤ _ := by simpa [v] using mul_le_mul_of_nonneg_left hv (show 0≤2*‖y-z‖ by positivity)

lemma facetShift_max_bound {n : ℕ} {s r C : ℝ} (hs : 0<s) (hr : 0<r) (hC : 0≤C)
    (Δ u : DVec n) (t : ℝ) (hΔ : ‖Δ‖≤C*s/r) :
    max 1 (‖u‖/s) ≤ (1+C)*max 1 (|t|/r)*max 1 (‖u-t•Δ‖/s) := by
  let a := max 1 (|t|/r)
  let b := max 1 (‖u-t•Δ‖/s)
  have ha : 1≤a := le_max_left _ _
  have hb : 1≤b := le_max_left _ _
  have hab : 1≤a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  apply max_le
  · nlinarith [mul_nonneg hC (show 0≤a*b by positivity)]
  · have H : ‖u‖≤‖u-t•Δ‖+ |t| * ‖Δ‖ := by
      simpa [norm_smul,Real.norm_eq_abs] using (norm_add_le (u-t•Δ) (t•Δ))
    have H' : ‖u‖/s≤b+C*a := by
      apply (div_le_iff₀ hs).mpr
      have H1 : ‖u-t•Δ‖≤b*s := (div_le_iff₀ hs).mp (le_max_right _ _)
      have H2 : |t|≤a*r := (div_le_iff₀ hr).mp (le_max_right _ _)
      have H3 : |t| *‖Δ‖≤a*r*(C*s/r) := mul_le_mul H2 hΔ (norm_nonneg _) (by positivity)
      have H4 : a*r*(C*s/r)=C*a*s := by field_simp [hr.ne']; ring
      rw [H4] at H3
      linarith [H,H1,H3]
    refine H'.trans ?_
    have H1 : b≤a*b := by nlinarith
    have H2 : a≤a*b := by nlinarith
    have H3 := mul_le_mul_of_nonneg_left H2 hC
    nlinarith

theorem facetJointKernel_bound {n : ℕ} (P : ActualPositiveBandlimitedKernel)
    (C : ℝ) (hC : 0≤C) : ∃ K : ℝ,0<K ∧
    ∀ (s r : ℝ),0<s→0<r→∀ (Δ u : DVec n) (t : ℝ),‖Δ‖≤C*s/r→
      ‖actualSmoothKernel P r t‖*‖facetScaledKernel n s (u-t•Δ)‖≤
        K*poissonEnvelope r t*facetRadialEnvelope s u := by
  obtain ⟨Kψ,hKψ,hψ⟩ := facetSchwartz_weighted_bound P.ψ (n+3)
  obtain ⟨Kκ,hKκ,hκ⟩ := facetSchwartz_weighted_bound (facetAmbientInverse n) (n+1)
  let K := 2*Kψ*Kκ*(1+C)^(n+1)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro s r hs hr Δ u t hΔ
  let a := max 1 (|t|/r)
  let b := max 1 (‖u-t•Δ‖/s)
  let c := max 1 (‖u‖/s)
  have ha : 0<a := zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0<b := zero_lt_one.trans_le (le_max_left _ _)
  have hc : 0<c := zero_lt_one.trans_le (le_max_left _ _)
  have Hψ : ‖P.ψ (t/r)‖*a^(n+3)≤Kψ := by simpa [a,Real.norm_eq_abs,abs_div,abs_of_pos hr] using hψ (t/r)
  have Hκ : ‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖*b^(n+1)≤Kκ := by
    simpa [b,norm_smul,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos (inv_pos.mpr hs),div_eq_inv_mul,mul_comm] using hκ (s⁻¹•(u-t•Δ))
  have Hs : c^(n+1)≤((1+C)*a*b)^(n+1) := pow_le_pow_left₀ hc.le
    (facetShift_max_bound hs hr hC Δ u t hΔ) _
  have Ht : 1+(t/r)^2≤2*a^2 := by
    have H1 : 1≤a := le_max_left _ _
    have H2 : |t/r|≤a := by simpa [a,abs_div,abs_of_pos hr] using (le_max_right 1 (|t|/r))
    nlinarith [sq_abs (t/r),mul_nonneg (sub_nonneg.mpr H2) (show 0≤a+|t/r| by positivity)]
  unfold actualSmoothKernel facetScaledKernel poissonEnvelope facetRadialEnvelope
  rw [norm_mul,norm_mul,norm_inv,norm_inv,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hs]
  change r⁻¹*‖P.ψ (t/r)‖*((s^n)⁻¹*‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖)≤K*(r/(r^2+t^2))*((s^n)⁻¹/c^(n+1))
  have Hψκ := mul_le_mul Hψ Hκ (by positivity) hKψ.le
  have H' := mul_le_mul (mul_le_mul_of_nonneg_left Hs
    (show 0≤‖P.ψ (t/r)‖*‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖ by positivity)) Ht (by positivity) (by positivity)
  have H'' : ‖P.ψ (t/r)‖*‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖*c^(n+1)*(1+(t/r)^2)≤K := by
    refine H'.trans ?_
    rw [show n+3=n+1+2 by omega,pow_add] at Hψκ
    unfold K
    calc
      _ = 2*(1+C)^(n+1)*((‖P.ψ (t/r)‖*a^(n+1)*a^2)*(‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖*b^(n+1))) := by rw [mul_pow,mul_pow]; ring
      _ ≤ _ := by
        have HH : ‖P.ψ (t/r)‖*a^(n+1)*a^2* (‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖*b^(n+1))≤Kψ*Kκ := by simpa [mul_assoc] using Hψκ
        nlinarith [mul_le_mul_of_nonneg_left HH (show 0≤2*(1+C)^(n+1) by positivity)]
  have Hden : r^2*(1+(t/r)^2)=r^2+t^2 := by field_simp [hr.ne'] <;> ring
  let D := r⁻¹*(s^n)⁻¹/(c^(n+1)*(1+(t/r)^2))
  have H0 : 0≤D := by dsimp [D]; positivity
  have H3 := mul_le_mul_of_nonneg_right H'' H0
  convert H3 using 1
  · dsimp [D]
    field_simp [hr.ne',hs.ne',hc.ne',show 1+(t/r)^2≠0 by positivity]
    <;> ring
  · dsimp [D]
    rw [← Hden]
    field_simp [hr.ne',hs.ne',hc.ne',show 1+(t/r)^2≠0 by positivity]
    <;> ring

end
end R411
