import AcuteSets.OuterStoploss

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem normalPhi_shift (q x : ℝ) : normalPhi (q+x)=normalPhi q*Real.exp (-q*x-x^2/2) := by
  rw [normalPhi_formula,normalPhi_formula,mul_assoc,←Real.exp_add]
  congr 2
  ring

/-- Exact exponential tilt of the real Gaussian tail over the entire
half-line, with its actual translation-invariant Lebesgue measure. -/
theorem tilted_gaussian_tail (q c : ℝ) :
    (∫ z in Ioi q,normalPhi z*Real.exp (-c*(z-q)))=normalPhi q*millsMoment (q+c) 0 := by
  let F := fun z : ℝ=>normalPhi z*Real.exp (-c*(z-q))
  have hp := measurePreserving_add_left (volume : Measure ℝ) q
  have he : (fun x : ℝ=>q+x) ⁻¹' Ioi q=Ioi 0 := by ext x;change q<q+x↔0<x;constructor <;> intro hx <;> linarith
  have h := hp.setIntegral_preimage_emb (MeasurableEquiv.addLeft q).measurableEmbedding F (Ioi q)
  rw [he] at h
  have hshift (x : ℝ) : F (q+x)=normalPhi q*millsIntegrand (q+c) 0 x := by
    unfold F millsIntegrand
    rw [normalPhi_shift,pow_zero,one_mul,mul_assoc,←Real.exp_add]
    congr 2;ring
  simp_rw [hshift] at h
  rw [integral_const_mul] at h
  exact h.symm

theorem tilted_gaussian_integrable (q : ℝ) {c : ℝ} (hc : 0≤c) :
    IntegrableOn (fun z=>normalPhi z*Real.exp (-c*(z-q))) (Ioi q) := by
  have hm : Measurable (fun z=>normalPhi z*Real.exp (-c*(z-q))) := by
    rw [show normalPhi=(fun x=>(Real.sqrt (2*Real.pi))⁻¹*Real.exp (-x^2/2)) from funext normalPhi_formula]
    fun_prop
  apply normalPhi_integrable.integrableOn.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (normalPhi_pos _).le (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (normalPhi_pos _).le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sub_nonneg.mpr hz.le)))

/-- Exact original Mills expression for the comparison expectation. -/
theorem exponentialComparison_eq {t h b : ℝ} (ht : 0<t) (hb : 0<b) :
    (∫ z,exponentialComparison t h b z ∂gaussianReal 0 1)=
      b*(normalQ (h/t)-normalPhi (h/t)*millsMoment (h/t+t/b) 0) := by
  let q:=h/t
  have heq : t*q=h := by dsimp [q];field_simp
  have he (z : ℝ) : normalPhi z • exponentialComparison t h b z=
      (Ioi q).indicator (fun z=>b*(normalPhi z-normalPhi z*Real.exp (-(t/b)*(z-q)))) z := by
    rw [smul_eq_mul,exponentialComparison]
    by_cases hz : q<z
    · rw [indicator_of_mem (show z∈Ioi q from hz)]
      have ht' : 0≤t*z-h := by nlinarith [mul_le_mul_of_nonneg_left hz.le ht.le]
      rw [max_eq_left ht']
      have hex : -( (t*z-h)/b)= -(t/b)*(z-q) := by field_simp [hb.ne'];nlinarith
      rw [hex]
      ring
    · rw [indicator_of_notMem (show z∉Ioi q from hz)]
      have ht' : t*z-h≤0 := by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hz) ht.le]
      rw [max_eq_right ht',zero_div,neg_zero,Real.exp_zero,sub_self,mul_zero,mul_zero]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  change (∫ z,normalPhi z • exponentialComparison t h b z)=_
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_sub normalPhi_integrable.integrableOn (tilted_gaussian_integrable q (div_nonneg ht.le hb.le)),
    tilted_gaussian_tail,Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=(volume:Measure ℝ))),←normalQ_integral]

/-- Original rational K_out for every positive nonnegative rational
comparison scale; the true Mills integral is bounded by the 20-step
exact continued fraction and the original rational Gaussian constants. -/
theorem exterior_rational_minorant (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ) {b : ℚ} (hb : 0<b) :
    (((max 0 (b*(3819-3815*Certificate.mills (Certificate.q+Certificate.t/b))/10000)):ℚ):ℝ)≤outGainReal μ paperT paperH b := by
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have ht : 0<paperT := by norm_num [paperT]
  have hh : 0≤paperH := by norm_num [paperH]
  have h := exterior_stoploss_lower μ hμ hstop ht hh hb'
  rw [exponentialComparison_eq ht hb'] at h
  have htq : paperH/paperT=3/10 := by norm_num [paperH,paperT]
  rw [htq] at h
  let v : ℚ := Certificate.q+Certificate.t/b
  have hv : 0<v := add_pos_of_pos_of_nonneg (by norm_num [Certificate.q]) (div_nonneg (by norm_num [Certificate.t]) hb.le)
  have hM := millsMoment_twenty_upper hv
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hmpos := (millsMoment_pos hv'.le 0).le
  have hMpos := hmpos.trans hM
  have hcast : (v:ℝ)=3/10+paperT/(b:ℝ) := by unfold v;push_cast;norm_num [Certificate.q,Certificate.t,paperT]
  rw [←hcast] at h
  have hprod : normalPhi (3/10)*millsMoment (v:ℝ) 0≤(3815/10000:ℝ)*(Certificate.mills v:ℝ) :=
    mul_le_mul normalPhi_at_q_lt.le hM hmpos (by norm_num)
  have hl : (b:ℝ)*((3819/10000:ℝ)-(3815/10000:ℝ)*(Certificate.mills v:ℝ))≤outGainReal μ paperT paperH b :=
    (mul_le_mul_of_nonneg_left (by linarith [normalQ_at_q_gt] : (3819/10000:ℝ)-(3815/10000:ℝ)*(Certificate.mills v:ℝ)≤normalQ (3/10)-normalPhi (3/10)*millsMoment (v:ℝ) 0) hb'.le).trans h
  have hnon : 0≤outGainReal μ paperT paperH b := integral_nonneg (exponentialComparison_nonneg hb') |>.trans (exterior_stoploss_lower μ hμ hstop ht hh hb')
  rw [Rat.cast_max]
  push_cast
  change max 0 ((b:ℝ)*(3819-3815*(Certificate.mills v:ℝ))/10000)≤_
  apply max_le hnon
  convert hl using 1 <;> ring

end AcuteSets
