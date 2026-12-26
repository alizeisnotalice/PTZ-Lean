import AcuteSets.GaussianNumbers

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped ENNReal

def paperT : ℝ := 1/40
def paperH : ℝ := 3/400
def paperQ : ℝ := 3/10

def innerLength (h b r : ℝ) := min h (b*max (r-h) 0)

theorem innerLength_nonneg {h b : ℝ} (hh : 0≤h) (hb : 0≤b) (r : ℝ) : 0≤ innerLength h b r :=
  le_min hh (mul_nonneg hb (le_max_right _ _))

theorem innerLength_le (h b r : ℝ) : innerLength h b r≤h := min_le_left _ _

theorem innerLength_continuous (h b : ℝ) : Continuous (innerLength h b) := by unfold innerLength;fun_prop

theorem innerLength_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {h b : ℝ} (hh : 0≤h) (hb : 0≤b) : Integrable (innerLength h b) μ := by
  apply (integrable_const h).mono' (innerLength_continuous h b).aestronglyMeasurable
  exact ae_of_all _ (fun r=>by rw [Real.norm_eq_abs,abs_of_nonneg (innerLength_nonneg hh hb r)];exact innerLength_le _ _ _)

theorem innerLength_square_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {h b : ℝ} (hh : 0≤h) (hb : 0≤b) : Integrable (fun r=>innerLength h b r^2) μ := by
  apply (integrable_const (h^2)).mono' ((innerLength_continuous h b).pow 2).aestronglyMeasurable
  exact ae_of_all _ (fun r=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (innerLength_nonneg hh hb r) (innerLength_le _ _ _) 2)

theorem innerLength_truncated_bound {h b r : ℝ} (hh : 0≤h) (hb : 0<b) :
    b*min r (h/b)≤ innerLength h b r+b*h := by
  have hm : b*min r (h/b)≤b*r := mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le
  have hm' : b*min r (h/b)≤h := by
    calc _ ≤ b*(h/b) := mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
         _ = _ := by field_simp
  by_cases hr : r≤h
  · rw [innerLength,max_eq_right (sub_nonpos.mpr hr),mul_zero,min_eq_right hh,zero_add]
    exact hm.trans (mul_le_mul_of_nonneg_left hr hb.le)
  · rw [innerLength,max_eq_left (sub_nonneg.mpr (le_of_not_ge hr))]
    by_cases ha : h≤b*(r-h)
    · rw [min_eq_left ha];exact hm'.trans (le_add_of_nonneg_right (mul_nonneg hb.le hh))
    · rw [min_eq_right (le_of_not_ge ha)];nlinarith

/-- Integrability of the genuine clipped radius for every clipping scale. -/
theorem radius_min_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    {v : ℝ} (hv : 0≤v) : Integrable (fun r=>min r v) μ := by
  have hm : Continuous (fun r : ℝ=>min r v) := continuous_id.min continuous_const
  apply (integrable_const v).mono' hm.aestronglyMeasurable
  filter_upwards [hμ] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min hr hv)]
  exact min_le_right _ _

theorem innerLength_mean_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ)
    {h b : ℝ} (hh : 0≤h) (hb : 0<b) :
    b*(1-Real.exp (-(h/b))-h)≤∫ r,innerLength h b r ∂μ := by
  have hi := radius_min_integrable μ hμ (div_nonneg hh hb.le)
  have hI := innerLength_integrable μ hh hb.le
  have hmean : (∫ r,b*min r (h/b) ∂μ)≤∫ r,innerLength h b r+b*h ∂μ := integral_mono (hi.const_mul b) (hI.add (integrable_const (b*h))) (fun r=>innerLength_truncated_bound hh hb (r:=r))
  rw [integral_const_mul,integral_add hI (integrable_const (b*h)),integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] at hmean
  have he := mul_le_mul_of_nonneg_left (hstop (h/b) (div_nonneg hh hb.le)) hb.le
  linarith

theorem innerLength_jensen (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {h b : ℝ} (hh : 0≤h) (hb : 0≤b) :
    (∫ r,innerLength h b r ∂μ)^2≤∫ r,innerLength h b r^2 ∂μ := by
  let y := ∫ r,innerLength h b r ∂μ
  have hI := innerLength_integrable μ hh hb
  have hI2 := innerLength_square_integrable μ hh hb
  have hpos : 0≤∫ r,(innerLength h b r-y)^2 ∂μ := integral_nonneg (fun r=>sq_nonneg _)
  have he : (fun r : ℝ=>(innerLength h b r-y)^2)=(fun r=>innerLength h b r^2-(2*y)*innerLength h b r+y^2) := by funext r;ring
  have hs : Integrable (fun r=>innerLength h b r^2-(2*y)*innerLength h b r) μ := hI2.sub (hI.const_mul (2*y))
  rw [he,integral_add hs (integrable_const (y^2)),integral_sub hI2 (hI.const_mul (2*y)),integral_const_mul,integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] at hpos
  change y^2≤_
  change 0≤(∫ r,innerLength h b r^2 ∂μ)-2*y*y+y^2 at hpos
  linarith

/-- The manuscript's near-interior affine Gaussian estimate integrated
up to the literal variable endpoint. -/
theorem inner_interval_affine {a : ℝ} (ha : 0≤a) (hA : a≤paperH) :
    19*a/50+a^2/(5*paperT)≤∫ η in (0:ℝ)..a,normalQ ((paperH-η)/paperT) := by
  let F := fun x : ℝ=>19/50+2*x/(5*paperT)
  have hc : Continuous F := by unfold F;fun_prop
  have hqm : Measurable (fun x=>normalQ ((paperH-x)/paperT)) := normalQ_measurable.comp (by fun_prop)
  have hqi : IntervalIntegrable (fun x=>normalQ ((paperH-x)/paperT)) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha]
    apply Measure.integrableOn_of_bounded isCompact_Icc.measure_ne_top hqm.aestronglyMeasurable
    exact ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (normalQ_nonneg _)];exact normalQ_le_one _)
  have h := intervalIntegral.integral_mono_on ha (hc.intervalIntegrable 0 a) hqi (fun x hx=>by
    have h0 : 0≤(paperH-x)/paperT := div_nonneg (sub_nonneg.mpr (hx.2.trans hA)) (by norm_num [paperT])
    have he := normalQ_affine h0
    have hE : F x=1/2-2*((paperH-x)/paperT)/5 := by dsimp [F,paperH,paperT];ring
    rw [hE]
    exact he)
  let G := fun x : ℝ=>19*x/50+x^2/(5*paperT)
  have hd (x : ℝ) : HasDerivAt G (F x) x := by
    convert (((hasDerivAt_id x).const_mul (19:ℝ)).div_const 50).add ((hasDerivAt_pow 2 x).div_const (5*paperT)) using 1 <;> simp [G,F,paperT] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hc.intervalIntegrable 0 a)] at h
  simpa [G] using h

theorem inner_interval_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ} (hb : 0≤b) :
    Integrable (fun r=>∫ η in (0:ℝ)..innerLength paperH b r,normalQ ((paperH-η)/paperT)) μ := by
  have hm : Measurable (fun r=>inBand paperT paperH b r) := by
    change Measurable ((fun p : ℝ×ℝ=>inBand paperT paperH p.1 p.2) ∘ (fun r=>(b,r)))
    exact (inBand_measurable paperT paperH).comp (measurable_const.prodMk measurable_id)
  have hfin : (∫⁻ r,inBand paperT paperH b r ∂μ)≠∞ := ne_top_of_le_ne_top (Qe_scaled_finite (by norm_num [paperT]) le_rfl) (inGain_le_tail μ paperT paperH b)
  have hI := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  apply hI.congr
  exact ae_of_all _ (fun r=>inBand_literal paperT paperH b r (by norm_num [paperH]) hb)

/-- Original K_in rational lower bound at every nonnegative rational b. -/
theorem interior_rational_minorant (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ) {b : ℚ} (hb : 0<b) :
    let a : ℝ := (max 0 (b*(1-1/Certificate.P (Certificate.h/b) 12-Certificate.h)):ℚ)
    19*a/50+a*a/(5*paperT)≤ inGainReal μ paperT paperH b := by
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hh : 0≤paperH := by norm_num [paperH]
  let Y := innerLength paperH (b:ℝ)
  let y := ∫ r,Y r ∂μ
  have hy : 0≤y := integral_nonneg (innerLength_nonneg hh hb'.le)
  have hym := innerLength_mean_lower μ hμ hstop hh hb'
  have hexp := Certificate.exp_negative_le_inv_P (r:=Certificate.h/b) (div_nonneg (by norm_num [Certificate.h,Certificate.q,Certificate.t]) hb.le) 12
  have heq : ((Certificate.h/b:ℚ):ℝ)=paperH/(b:ℝ) := by push_cast;norm_num [Certificate.h,Certificate.q,Certificate.t,paperH]
  rw [heq] at hexp
  let a : ℝ := max 0 ((b:ℝ)*(1-((Certificate.P (Certificate.h/b) 12:ℚ):ℝ)⁻¹-paperH))
  have ha : 0≤a := le_max_left _ _
  have hay : a≤y := by
    apply max_le hy
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-((Certificate.P (Certificate.h/b) 12:ℚ):ℝ)⁻¹-paperH≤1-Real.exp (-(paperH/(b:ℝ)))-paperH) hb'.le).trans hym
  have hI := innerLength_integrable μ hh hb'.le
  have hI2 := innerLength_square_integrable μ hh hb'.le
  have hL : (∫ r,(19/50:ℝ)*innerLength paperH b r+(1/(5*paperT))*innerLength paperH b r^2 ∂μ)≤∫ r,(∫ η in (0:ℝ)..innerLength paperH b r,normalQ ((paperH-η)/paperT)) ∂μ := by
    apply integral_mono ((hI.const_mul (19/50:ℝ)).add (hI2.const_mul (1/(5*paperT)))) (inner_interval_integrable μ hb'.le)
    intro r
    change (19/50:ℝ)*innerLength paperH b r+(1/(5*paperT))*innerLength paperH b r^2≤_
    convert inner_interval_affine (innerLength_nonneg hh hb'.le r) (innerLength_le paperH b r) using 1 <;> ring
  rw [integral_add (hI.const_mul (19/50:ℝ)) (hI2.const_mul (1/(5*paperT))),integral_const_mul,integral_const_mul] at hL
  have hj := innerLength_jensen μ hh hb'.le
  have hsq := pow_le_pow_left₀ ha hay 2
  have hz : 0≤1/(5*paperT) := by norm_num [paperT]
  have h1 := mul_le_mul_of_nonneg_left (hay : a≤y) (by norm_num : (0:ℝ)≤19/50)
  have h2 := mul_le_mul_of_nonneg_left (hsq.trans hj) hz
  have hout : 19*a/50+a*a/(5*paperT)≤ inGainReal μ paperT paperH b := by
    change _≤∫ r,(∫ η in (0:ℝ)..innerLength paperH b r,normalQ ((paperH-η)/paperT)) ∂μ
    change (19/50:ℝ)*y+(1/(5*paperT))*(∫ r,Y r^2 ∂μ)≤_ at hL
    calc
      _ = (19/50:ℝ)*a+(1/(5*paperT))*a^2 := by ring
      _ ≤ (19/50:ℝ)*y+(1/(5*paperT))*(∫ r,Y r^2 ∂μ) := add_le_add h1 h2
      _ ≤ _ := hL
  dsimp only
  have haeq : ((max 0 (b*(1-1/Certificate.P (Certificate.h/b) 12-Certificate.h)):ℚ):ℝ)=a := by
    rw [Rat.cast_max];push_cast;norm_num [a,Certificate.h,Certificate.q,Certificate.t,paperH] <;> ring
  rw [haeq]
  exact hout

end AcuteSets
