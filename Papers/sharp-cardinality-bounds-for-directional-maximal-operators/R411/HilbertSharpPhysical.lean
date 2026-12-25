import R411.LineFiberL2
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

lemma conjugatePoissonKernel_sq_le (r t : ℝ) (hr : 0<r) :
    ‖conjugatePoissonKernel r t‖^2 ≤ (Real.pi*r)⁻¹*‖poissonKernel r t‖ := by
  unfold conjugatePoissonKernel poissonKernel
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤r/(Real.pi*(r^2+t^2))),sq_abs,div_pow]
  have hp : Real.pi≠0 := Real.pi_ne_zero
  have hq : r^2+t^2≠0 := by positivity
  have H : (Real.pi*r)⁻¹*(r/(Real.pi*(r^2+t^2)))=1/(Real.pi^2*(r^2+t^2)) := by
    field_simp [hp,hr.ne',hq]
    ring
  rw [H,mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg r) (show 0≤Real.pi^2*(r^2+t^2) by positivity)]

lemma conjugatePoissonKernel_memLp (r : ℝ) (hr : 0<r) : MemLp (conjugatePoissonKernel r) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (show Measurable (conjugatePoissonKernel r) from by unfold conjugatePoissonKernel; fun_prop).aestronglyMeasurable]
  apply ((poissonKernel_integrable r hr).norm.const_mul ((Real.pi*r)⁻¹)).mono'
    ((show Measurable (conjugatePoissonKernel r) from by unfold conjugatePoissonKernel; fun_prop).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact conjugatePoissonKernel_sq_le r t hr

lemma sharpTailKernel_measurable (r : ℝ) : Measurable (sharpTailKernel r) :=
  (measurable_const.mul Complex.continuous_ofReal.measurable.inv).indicator (measurable_symmetricTail r)

lemma poissonEnvelope_sq_integrable (r : ℝ) (hr : 0<r) :
    Integrable (fun t=>poissonEnvelope r t^2) := by
  apply ((poissonKernel_integrable r hr).norm.const_mul (Real.pi/r)).mono'
    (by unfold poissonEnvelope; exact (show Measurable (fun t : ℝ=>r/(r^2+t^2)) by fun_prop).pow_const 2 |>.aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),poissonEnvelope,poissonKernel,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have H : Real.pi/r*(r/(Real.pi*(r^2+t^2)))=1/(r^2+t^2) := by
    field_simp [hr.ne',Real.pi_ne_zero,show r^2+t^2≠0 by positivity]
  rw [H,div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg t) (show 0≤r^2+t^2 by positivity)]

lemma sharpTailKernel_memLp (r : ℝ) (hr : 0<r) : MemLp (sharpTailKernel r) 2 volume := by
  have hE : MemLp (poissonEnvelope r) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (show Measurable (poissonEnvelope r) by unfold poissonEnvelope; fun_prop).aestronglyMeasurable]
    simpa only [Real.norm_eq_abs,sq_abs] using poissonEnvelope_sq_integrable r hr
  have hD : MemLp (fun t=>sharpTailKernel r t-conjugatePoissonKernel r t) 2 volume := by
    apply hE.mono' ((sharpTailKernel_measurable r).sub
      (show Measurable (conjugatePoissonKernel r) from by unfold conjugatePoissonKernel; fun_prop)).aestronglyMeasurable
    filter_upwards with t
    exact sharpTail_conjugate_compare r t hr
  have H := hD.add (conjugatePoissonKernel_memLp r hr)
  exact H.ae_eq (Eventually.of_forall (fun t=>sub_add_cancel _ _))

lemma actualHilbertTrunc_eq_conv {n : ℕ} (v : DVec n) (r : ℝ) (f : DInput n) (x : DVec n) :
    actualHilbertTrunc v r f x=actualLineConv v (sharpTailKernel r) f x := by
  unfold actualHilbertTrunc actualLineConv
  rw [← integral_const_mul]
  change (∫ t in symmetricTail r, (Real.pi:ℂ)⁻¹*((t:ℂ)⁻¹*f (x-t•v)))=_
  rw [← integral_indicator (measurable_symmetricTail r)]
  congr 1
  funext t
  unfold sharpTailKernel
  by_cases h : t∈symmetricTail r
  · rw [indicator_of_mem h,indicator_of_mem h,mul_assoc]
  · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]

lemma sharpTail_conjugate_pointwise {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) :
    ‖actualHilbertTrunc v r f x - actualLineConv v (conjugatePoissonKernel r) f x‖ₑ
      ≤16*actualLineMax v f x := by
  rw [actualHilbertTrunc_eq_conv]
  have h1 : Integrable (fun t : ℝ=>sharpTailKernel r t*f (x-t•v)) := (sharpTailKernel_memLp r hr).integrable_mul hx
  have h2 : Integrable (fun t : ℝ=>conjugatePoissonKernel r t*f (x-t•v)) := (conjugatePoissonKernel_memLp r hr).integrable_mul hx
  unfold actualLineConv
  rw [← integral_sub h1 h2]
  simp_rw [← sub_mul]
  exact lineConv_envelope_bound v hr (sharpTail_conjugate_compare r · hr) hf x

lemma conjugatePoissonKernel_norm_antitone (r R t : ℝ) (hr : 0<r) (hR : r≤R) :
    ‖conjugatePoissonKernel R t‖ ≤ ‖conjugatePoissonKernel r t‖ := by
  unfold conjugatePoissonKernel
  have hRp : 0<R := hr.trans_le hR
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_div]
  rw [abs_of_pos (by positivity : 0<Real.pi*(R^2+t^2)),abs_of_pos (by positivity : 0<Real.pi*(r^2+t^2))]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  gcongr

lemma conjugatePoisson_conv_large_tendsto_fiber {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) :
    Tendsto (fun j=>actualLineConv v (conjugatePoissonKernel (bigRadius j)) f x) atTop (nhds 0) := by
  let g := fun t : ℝ=>‖conjugatePoissonKernel 1 t*f (x-t•v)‖
  have hg : Integrable g := ((conjugatePoissonKernel_memLp 1 (by norm_num)).integrable_mul hx).norm
  have H : Tendsto (fun j : ℕ=>∫ t,conjugatePoissonKernel (bigRadius j) t*f (x-t•v)) atTop
      (nhds (∫ _ : ℝ,(0:ℂ))) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro j
      exact ((show Measurable (conjugatePoissonKernel (bigRadius j)) from by unfold conjugatePoissonKernel; fun_prop).mul
        (hf.comp (by fun_prop))).aestronglyMeasurable
    · exact hg
    · intro j
      filter_upwards with t
      unfold g
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (conjugatePoissonKernel_norm_antitone 1 _ t (by norm_num)
        (show 1≤bigRadius j by unfold bigRadius; linarith [show 0≤(j:ℝ) by positivity])) (norm_nonneg _)
    · filter_upwards with t
      have H0 : Tendsto (fun j=>conjugatePoissonKernel (bigRadius j) t) atTop (nhds 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simp only [sub_zero]
        exact squeeze_zero (fun j=>norm_nonneg _) (fun j=>conjugatePoissonKernel_norm_bound _ t (bigRadius_pos j))
          bigRadius_inv_tendsto
      simpa using H0.mul (tendsto_const_nhds (x:=f (x-t•v)))
  simpa [actualLineConv] using H

def conjugateDiffScale (r R : ℝ) : ℝ := 1+|R^2-r^2|/(r*R)
lemma conjugateDiffScale_pos (r R : ℝ) (hr : 0<r) (hR : 0<R) : 0<conjugateDiffScale r R := by
  unfold conjugateDiffScale
  positivity

lemma conjugateDiffScale_bound (r R t : ℝ) (hr : 0<r) (hR : 0<R) :
    ‖conjugatePoissonKernel r t-conjugatePoissonKernel R t‖≤
      conjugateDiffScale r R*poissonEnvelope r t := by
  have H : conjugatePoissonKernel r t-conjugatePoissonKernel R t =
      (((R^2-r^2)/r:ℝ):ℂ) * conjugatePoissonKernel R t * (poissonEnvelope r t:ℂ) := by
    unfold conjugatePoissonKernel poissonEnvelope
    rw [← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_mul]
    congr 1
    field_simp [Real.pi_ne_zero,hr.ne',show r^2+t^2≠0 by positivity,show R^2+t^2≠0 by positivity]
    ring
  rw [H,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hr]
  rw [show ‖(poissonEnvelope r t:ℂ)‖=poissonEnvelope r t by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold poissonEnvelope; positivity)]]
  have hE : 0≤poissonEnvelope r t := by unfold poissonEnvelope; positivity
  calc
    _ ≤ (|R^2-r^2|/r*R⁻¹)*poissonEnvelope r t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (conjugatePoissonKernel_norm_bound R t hR) (by positivity)) hE
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      unfold conjugateDiffScale
      rw [← div_eq_mul_inv,div_div]
      linarith

lemma lineConvSymbol_scaled_ae {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hkI : Integrable k) (c : ℝ) (hc : 0<c)
    (hk : ∀ t, ‖k t‖≤c*poissonEnvelope r t) (u : ActualL2 n) :
    (actualFourierMultiplier (lineConvSymbol v k hkI) u : DVec n→ℂ)=ᵐ[volume] actualLineConv v k u := by
  let K : ℝ→ℂ := fun t=>(c:ℂ)⁻¹*k t
  have hI : Integrable K := hkI.const_mul _
  have hM : Measurable K := measurable_const.mul hkM
  have hB (t : ℝ) : ‖K t‖≤poissonEnvelope r t := by
    unfold K
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hk t) (inv_nonneg.mpr hc.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul])
  let A := envelopeConvLp v hr hM hB u
  have HA : A=actualFourierMultiplier (lineConvSymbol v K hI) u :=
    envelopeConvLp_eq_multiplier v hr hM hI hB u
  have H : actualFourierMultiplier (lineConvSymbol v k hkI) u=(c:ℂ)•A := by
    apply (actualFourierL2 n).injective
    rw [map_smul]
    apply Lp.ext
    rw [HA]
    filter_upwards [actualFourierMultiplier_freq_ae (lineConvSymbol v k hkI) u,
      actualFourierMultiplier_freq_ae (lineConvSymbol v K hI) u,
      Lp.coeFn_smul (c:ℂ) (actualFourierL2 n (actualFourierMultiplier (lineConvSymbol v K hI) u))]
      with ξ h1 h2 h3
    rw [h1,h3,Pi.smul_apply,h2,smul_eq_mul]
    change 𝓕 k (inner ℝ v ξ)*_ = (c:ℂ)*(𝓕 K (inner ℝ v ξ)*_)
    have HI : 𝓕 K (inner ℝ v ξ)=(c:ℂ)⁻¹*𝓕 k (inner ℝ v ξ) := by
      simp only [K,Real.fourierIntegral_eq',smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext t
      ring
    rw [HI,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),one_mul]
  rw [H]
  filter_upwards [Lp.coeFn_smul (c:ℂ) A,envelopeConvLp_ae v hr hM hB u] with x hx hy
  change A x=actualLineConv v K u x at hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy]
  unfold actualLineConv K
  simp_rw [mul_assoc]
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),one_mul]

lemma conjugatePoissonDiff_multiplier_sub_all {n : ℕ} (v : DVec n) (r R : ℝ)
    (hr : 0<r) (hR : 0<R) (u : ActualL2 n) :
    actualFourierMultiplier (lineConvSymbol v (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)
      (conjugatePoissonDiff_integrable r R hr hR)) u =
    actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u -
    actualFourierMultiplier (actualConjugatePoissonSymbol v R hR) u := by
  apply (actualFourierL2 n).injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (lineConvSymbol v (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)
      (conjugatePoissonDiff_integrable r R hr hR)) u,
    actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v r hr) u,
    actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v R hR) u,
    Lp.coeFn_sub (actualFourierL2 n (actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u))
      (actualFourierL2 n (actualFourierMultiplier (actualConjugatePoissonSymbol v R hR) u))] with ξ h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,h2,h3]
  change 𝓕 (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t) (inner ℝ v ξ)*_ =
    conjugatePoissonFreq r (inner ℝ v ξ)*_ - conjugatePoissonFreq R (inner ℝ v ξ)*_
  rw [conjugatePoissonDiff_fourier r R hr hR]
  simp only [sub_mul]

/-- The genuine conjugate Poisson integral on an arbitrary completed L²
input equals the completed Fourier sign/Poisson multiplier a.e. -/
theorem conjugatePoissonMultiplier_eq_physical_all {n : ℕ} (v : DVec n) (hv : v≠0)
    (r : ℝ) (hr : 0<r) (u : ActualL2 n) :
    (actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u : DVec n→ℂ)
      =ᵐ[volume] actualLineConv v (conjugatePoissonKernel r) u := by
  let A := actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u
  let F (j : ℕ) : ActualL2 n := A-actualFourierMultiplier
    (actualConjugatePoissonSymbol v (bigRadius j) (bigRadius_pos j)) u
  have hF : Tendsto F atTop (nhds A) := by
    simpa only [F,sub_zero] using (tendsto_const_nhds (x:=A)).sub
      (conjugatePoissonMultiplier_large_tendsto v u)
  have hu : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hFiber := lineFiber_memLp_ae v hv hu (Lp.memLp u)
  have hAe (j : ℕ) : (F j : DVec n→ℂ)=ᵐ[volume] fun x=>actualLineConv v (conjugatePoissonKernel r) u x-
      actualLineConv v (conjugatePoissonKernel (bigRadius j)) u x := by
    let k := fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel (bigRadius j) t
    have hI : Integrable k := conjugatePoissonDiff_integrable r _ hr (bigRadius_pos j)
    have hM : Measurable k := by unfold k conjugatePoissonKernel; fun_prop
    have hC := conjugateDiffScale_pos r (bigRadius j) hr (bigRadius_pos j)
    have H := lineConvSymbol_scaled_ae v r hr hM hI _ hC
      (fun t=>conjugateDiffScale_bound r (bigRadius j) t hr (bigRadius_pos j)) u
    rw [conjugatePoissonDiff_multiplier_sub_all v r (bigRadius j) hr (bigRadius_pos j) u] at H
    change (F j : DVec n→ℂ)=ᵐ[volume] actualLineConv v k u at H
    filter_upwards [H,hFiber] with x hx hfx
    rw [hx]
    unfold actualLineConv k
    simp_rw [sub_mul]
    have h1 : Integrable (fun t : ℝ=>conjugatePoissonKernel r t*u (x-t•v)) :=
      (conjugatePoissonKernel_memLp r hr).integrable_mul hfx
    have h2 : Integrable (fun t : ℝ=>conjugatePoissonKernel (bigRadius j) t*u (x-t•v)) :=
      (conjugatePoissonKernel_memLp _ (bigRadius_pos j)).integrable_mul hfx
    exact integral_sub h1 h2
  obtain ⟨ns,hns,hconv⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hconv,ae_all_iff.mpr hAe,hFiber] with x hx he hfx
  have H := (tendsto_const_nhds (x:=actualLineConv v (conjugatePoissonKernel r) u x)).sub
    (conjugatePoisson_conv_large_tendsto_fiber v hu x hfx)
  have H' := H.comp hns.tendsto_atTop
  have HT := hx.congr (fun j=>he (ns j))
  simpa using tendsto_nhds_unique HT H'

end
end R411
