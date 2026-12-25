import R411.PoissonL2Convolution
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

def actualPoissonSymbol {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r) : ActualSymbol n where
  m ξ := poissonFreq r (inner ℝ v ξ)
  C := 1
  measurable := by unfold poissonFreq; fun_prop
  bound ξ := by
    unfold poissonFreq
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by
      have H : 0 ≤ 2*Real.pi*r*|inner ℝ v ξ| := by positivity
      linarith)

def actualConjugatePoissonSymbol {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r) : ActualSymbol n where
  m ξ := conjugatePoissonFreq r (inner ℝ v ξ)
  C := 1
  measurable := ((actualSign1D_mikhlin 1).1.comp (by fun_prop)).mul
    (actualPoissonSymbol v r hr).measurable
  bound ξ := by
    unfold conjugatePoissonFreq
    rw [norm_mul]
    have H := (actualHilbertSymbol v).bound ξ
    change ‖actualSign1D (inner ℝ ξ v)‖ ≤ 1 at H
    have H' : ‖actualSign1D (inner ℝ v ξ)‖≤1 := by rw [real_inner_comm ξ v]; exact H
    exact (mul_le_mul H' ((actualPoissonSymbol v r hr).bound ξ) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

lemma poissonMultiplier_eq_physical {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    (u : ActualL2 n) :
    (actualFourierMultiplier (actualPoissonSymbol v r hr) u : DVec n→ℂ)=ᵐ[volume]
     actualLineConv v (poissonKernel r) u := by
  have hm : Measurable (poissonKernel r) := by unfold poissonKernel; fun_prop
  have hb := poissonKernel_norm_le_envelope r
  have hb' : ∀ t, ‖poissonKernel r t‖≤poissonEnvelope r t := fun t=>hb t hr
  have H := envelopeConvLp_eq_multiplier v hr hm (poissonKernel_integrable r hr) hb' u
  have H' : actualFourierMultiplier (lineConvSymbol v (poissonKernel r) (poissonKernel_integrable r hr)) u =
      actualFourierMultiplier (actualPoissonSymbol v r hr) u := by
    apply actualFourierMultiplier_congr
    intro ξ
    exact congrFun (poissonKernel_fourier r hr) (inner ℝ v ξ)
  rw [← H',← H]
  exact envelopeConvLp_ae v hr hm hb' u

lemma conjugatePoissonMultiplier_comp {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    (u : ActualL2 n) : actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u =
    actualFourierMultiplier (actualPoissonSymbol v r hr) (actualFourierMultiplier (actualHilbertSymbol v) u) := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v r hr) u,
    actualFourierMultiplier_freq_ae (actualPoissonSymbol v r hr) (actualFourierMultiplier (actualHilbertSymbol v) u),
    actualFourierMultiplier_freq_ae (actualHilbertSymbol v) u] with ξ h1 h2 h3
  rw [h1,h2,h3]
  change (actualSign1D (inner ℝ v ξ)*poissonFreq r (inner ℝ v ξ)) * _ =
    poissonFreq r (inner ℝ v ξ)*(actualSign1D (inner ℝ ξ v)*_)
  rw [real_inner_comm ξ v]
  ring

lemma multiplier_tendsto_zero {n : ℕ} (m : ℕ→ActualSymbol n)
    (hC : ∀ j,(m j).C≤1) (hlim : ∀ ξ,Tendsto (fun j=>(m j).m ξ) atTop (nhds 0))
    (u : ActualL2 n) : Tendsto (fun j=>actualFourierMultiplier (m j) u) atTop (nhds 0) := by
  let F := actualFourierL2 n u
  have hF : Integrable (fun ξ=>‖F ξ‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have H : Tendsto (fun j : ℕ=>∫ ξ,‖(m j).m ξ*F ξ‖^2) atTop (nhds (∫ _ : DVec n,(0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ=>‖F ξ‖^2)
    · intro j
      exact ((m j).measurable.mul (Lp.stronglyMeasurable F).measurable).norm.pow_const 2 |>.aestronglyMeasurable
    · exact hF
    · intro j
      filter_upwards with ξ
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul]
      have H0 := ((m j).bound ξ).trans (hC j)
      gcongr
      exact (mul_le_mul_of_nonneg_right H0 (norm_nonneg (F ξ))).trans_eq (one_mul _)
    · filter_upwards with ξ
      simpa using ((hlim ξ).mul (tendsto_const_nhds (x:=F ξ))).norm.pow 2
  have HE (j : ℕ) : ‖actualFourierMultiplier (m j) u‖^2= ∫ ξ,‖(m j).m ξ*F ξ‖^2 := by
    rw [← (actualFourierL2 n).norm_map,actualL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [actualFourierMultiplier_freq_ae (m j) u] with ξ hx
    rw [hx]
  simp_rw [← HE,integral_zero] at H
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have HS := (Real.continuous_sqrt.tendsto (0:ℝ)).comp H
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using HS

def bigRadius (j : ℕ) : ℝ := (j:ℝ)+1
lemma bigRadius_pos (j : ℕ) : 0<bigRadius j := by unfold bigRadius; positivity
lemma bigRadius_tendsto : Tendsto bigRadius atTop atTop := by
  exact ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    (fun j=>by simp [bigRadius,Function.comp_def])
lemma bigRadius_inv_tendsto : Tendsto (fun j=>(bigRadius j)⁻¹) atTop (nhds 0) := by
  convert abelDelta_tendsto using 1
  funext j
  simp [bigRadius,abelDelta,one_div]

lemma conjugatePoissonFreq_tendsto (s : ℝ) :
    Tendsto (fun j=>conjugatePoissonFreq (bigRadius j) s) atTop (nhds 0) := by
  by_cases hs : s=0
  · simp [hs,conjugatePoissonFreq,actualSign1D,tendsto_const_nhds]
  · have hc : -2*Real.pi*|s|<0 := by
      have H := abs_pos.mpr hs
      nlinarith [Real.pi_pos]
    have H := (Real.tendsto_exp_atBot.comp (bigRadius_tendsto.atTop_mul_neg hc tendsto_const_nhds)).ofReal.const_mul (actualSign1D s)
    convert H using 1
    · funext j
      unfold conjugatePoissonFreq poissonFreq
      simp only [Function.comp_apply]
      congr 2
      ring
    · simp

lemma conjugatePoissonMultiplier_large_tendsto {n : ℕ} (v : DVec n) (u : ActualL2 n) :
    Tendsto (fun j=>actualFourierMultiplier (actualConjugatePoissonSymbol v (bigRadius j) (bigRadius_pos j)) u)
      atTop (nhds 0) :=
  multiplier_tendsto_zero _ (fun j=>le_rfl) (fun ξ=>conjugatePoissonFreq_tendsto (inner ℝ v ξ)) u

lemma conjugatePoissonKernel_norm_bound (r t : ℝ) (hr : 0<r) :
    ‖conjugatePoissonKernel r t‖≤r⁻¹ := by
  unfold conjugatePoissonKernel
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (show 0<Real.pi*(r^2+t^2) by positivity)]
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity) hr).mpr
  have H0 : |t| * r≤r^2+t^2 := by nlinarith [sq_abs t,sq_nonneg (r-|t|)]
  have Hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  exact H0.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right Hπ (show 0≤r^2+t^2 by positivity))

lemma conjugatePoisson_conv_integrable {n : ℕ} (v : DVec n) (hv : v≠0) (r : ℝ) (hr : 0<r)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    Integrable (fun t : ℝ=>conjugatePoissonKernel r t*f (x-t•v)) := by
  have hf : Integrable (fun t : ℝ=>f (x-t•v)) := by
    simpa [sub_eq_add_neg,smul_neg] using line_schwartz_integrable x (-v) (neg_ne_zero.mpr hv) f
  exact hf.bdd_mul ((show Measurable (conjugatePoissonKernel r) by unfold conjugatePoissonKernel; fun_prop).aestronglyMeasurable)
    ⟨r⁻¹,fun t=>conjugatePoissonKernel_norm_bound r t hr⟩

lemma conjugatePoisson_conv_large_tendsto {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    Tendsto (fun j=>actualLineConv v (conjugatePoissonKernel (bigRadius j)) f x) atTop (nhds 0) := by
  have hf : Integrable (fun t : ℝ=>f (x-t•v)) := by
    simpa [sub_eq_add_neg,smul_neg] using line_schwartz_integrable x (-v) (neg_ne_zero.mpr hv) f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply squeeze_zero (fun j=>norm_nonneg _) (fun j=>show ‖actualLineConv v (conjugatePoissonKernel (bigRadius j)) f x‖ ≤
    (bigRadius j)⁻¹*(∫ t,‖f (x-t•v)‖) from by
    unfold actualLineConv
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (conjugatePoissonKernel_norm_bound _ _ (bigRadius_pos j)) (norm_nonneg _))
  simpa using bigRadius_inv_tendsto.mul_const (∫ t,‖f (x-t•v)‖)

lemma conjugatePoissonDiffLp_eq_sub {n : ℕ} (v : DVec n) (r R : ℝ)
    (hr : 0<r) (hR : 0<R) (f : 𝓢(DVec n,ℂ)) :
    actualFourierMultiplier (lineConvSymbol v (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)
      (conjugatePoissonDiff_integrable r R hr hR)) (schwartzEmbed n f) =
    actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f) -
    actualFourierMultiplier (actualConjugatePoissonSymbol v R hR) (schwartzEmbed n f) := by
  apply (actualFourierL2 n).injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (lineConvSymbol v (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)
      (conjugatePoissonDiff_integrable r R hr hR)) (schwartzEmbed n f),
    actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f),
    actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v R hR) (schwartzEmbed n f),
    Lp.coeFn_sub (actualFourierL2 n (actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f)))
      (actualFourierL2 n (actualFourierMultiplier (actualConjugatePoissonSymbol v R hR) (schwartzEmbed n f)))] with ξ h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,h2,h3]
  change 𝓕 (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t) (inner ℝ v ξ)*_ =
    conjugatePoissonFreq r (inner ℝ v ξ)*_ - conjugatePoissonFreq R (inner ℝ v ξ)*_
  rw [conjugatePoissonDiff_fourier r R hr hR]
  simp only [sub_mul]

/-- Every true Schwartz-line conjugate Poisson integral is the original
completed L² sign multiplier followed by positive Poisson convolution. -/
theorem conjugatePoissonMultiplier_eq_physical_schwartz {n : ℕ} (v : DVec n) (hv : v≠0)
    (r : ℝ) (hr : 0<r) (f : 𝓢(DVec n,ℂ)) :
    (actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f) : DVec n→ℂ)
      =ᵐ[volume] actualLineConv v (conjugatePoissonKernel r) f := by
  let A := actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f)
  let F (j : ℕ) : ActualL2 n := A-actualFourierMultiplier
    (actualConjugatePoissonSymbol v (bigRadius j) (bigRadius_pos j)) (schwartzEmbed n f)
  have hF : Tendsto F atTop (nhds A) := by
    simpa only [F,sub_zero] using (tendsto_const_nhds (x:=A)).sub (conjugatePoissonMultiplier_large_tendsto v (schwartzEmbed n f))
  have hAe (j : ℕ) : (F j : DVec n→ℂ)=ᵐ[volume] fun x=>actualLineConv v (conjugatePoissonKernel r) f x-
      actualLineConv v (conjugatePoissonKernel (bigRadius j)) f x := by
    let k := fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel (bigRadius j) t
    have hI : Integrable k := conjugatePoissonDiff_integrable r _ hr (bigRadius_pos j)
    have hM : Measurable k := by unfold k conjugatePoissonKernel; fun_prop
    have H := actualLineConv_eq_multiplier v hI hM f
    rw [conjugatePoissonDiffLp_eq_sub v r (bigRadius j) hr (bigRadius_pos j) f] at H
    change (actualLineConv_memLp v hI hM f).toLp (actualLineConv v k f)=F j at H
    rw [← H]
    filter_upwards [(actualLineConv_memLp v hI hM f).coeFn_toLp] with x hx
    rw [hx]
    unfold actualLineConv k
    simp_rw [sub_mul]
    exact integral_sub (conjugatePoisson_conv_integrable v hv r hr f x)
      (conjugatePoisson_conv_integrable v hv _ (bigRadius_pos j) f x)
  obtain ⟨ns,hns,hconv⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hconv,ae_all_iff.mpr hAe] with x hx he
  have H := (tendsto_const_nhds (x:=actualLineConv v (conjugatePoissonKernel r) f x)).sub
    (conjugatePoisson_conv_large_tendsto v hv f x)
  have H' := H.comp hns.tendsto_atTop
  have HT := hx.congr (fun j=>he (ns j))
  simpa using tendsto_nhds_unique HT H'

end
end R411
