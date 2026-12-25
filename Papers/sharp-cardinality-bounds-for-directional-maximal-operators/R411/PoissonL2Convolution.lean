import R411.PoissonMaxControl
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

lemma ae_line_congr {n : ℕ} (v : DVec n) {f g : DInput n}
    (hf : Measurable f) (hg : Measurable g) (h : f=ᵐ[volume]g) :
    ∀ᵐ x : DVec n ∂volume, ∀ᵐ t : ℝ ∂volume, f (x-t•v)=g (x-t•v) := by
  have he : MeasurableSet {z : ℝ×DVec n | f (z.2-z.1•v)=g (z.2-z.1•v)} :=
    measurableSet_eq_fun (hf.comp (by fun_prop)) (hg.comp (by fun_prop))
  apply (Measure.ae_ae_comm he).mp
  filter_upwards with t
  let T : DVec n→DVec n := fun x=>x-t•v
  have hT : MeasurePreserving T volume volume := measurePreserving_sub_right volume (t•v)
  exact ae_eq_comp hT.measurable.aemeasurable (by rw [hT.map_eq]; exact h)

lemma actualLineConv_congr_ae {n : ℕ} (v : DVec n) (k : ℝ→ℂ)
    {f g : DInput n} (hf : Measurable f) (hg : Measurable g) (h : f=ᵐ[volume]g) :
    actualLineConv v k f=ᵐ[volume]actualLineConv v k g := by
  filter_upwards [ae_line_congr v hf hg h] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]

lemma actualLineConv_measurable {n : ℕ} (v : DVec n) {k : ℝ→ℂ} (hk : Measurable k)
    {f : DInput n} (hf : Measurable f) : Measurable (actualLineConv v k f) := by
  have H : StronglyMeasurable (fun z : DVec n×ℝ=>k z.2*f (z.1-z.2•v)) :=
    ((hk.comp measurable_snd).mul (hf.comp (by fun_prop))).stronglyMeasurable
  exact H.integral_prod_right.measurable

lemma eLpNorm_two_square_eq {n : ℕ} (f : DInput n) :
    (eLpNorm f 2 volume)^2 = ∫⁻ x, ‖f x‖ₑ^2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  norm_num [ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_ofNat,← ENNReal.rpow_mul]
  norm_num

lemma line_max_finite_ae {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    (hL : MemLp f 2 volume) : ∀ᵐ x ∂volume, actualLineMax v f x<⊤ := by
  have H := actualLineMax_square_bound v hf
  have H' : (∫⁻ x, (actualLineMax v f x)^2)<⊤ :=
    H.trans_lt (by rw [← eLpNorm_two_square_eq]; exact ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hL.eLpNorm_lt_top))
  filter_upwards [ae_lt_top ((actualLineMax_measurable v hf).pow_const 2) H'.ne] with x hx
  by_contra hn
  rw [not_lt,top_le_iff] at hn
  simp [hn] at hx

lemma lineConv_envelope_bound {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) (x : DVec n) :
    ‖actualLineConv v k f x‖ₑ≤16*actualLineMax v f x := by
  unfold actualLineConv
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  exact (lintegral_mono (fun t=>by
    rw [enorm_mul,← ofReal_norm]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hk t)) _)).trans
    (poissonEnvelope_line_bound v r hr hf x)

lemma lineConv_envelope_integrable_ae {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Integrable (fun t : ℝ=> k t*f (x-t•v)) := by
  filter_upwards [line_max_finite_ae v hf hL] with x hx
  refine ⟨(hkM.mul (hf.comp (by fun_prop))).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine ((lintegral_mono (fun t=>by
    rw [enorm_mul,← ofReal_norm]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hk t)) _)).trans
    (poissonEnvelope_line_bound v r hr hf x)).trans_lt (ENNReal.mul_lt_top (by norm_num) hx)

lemma lineConv_envelope_sq_bound {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) :
    (eLpNorm (actualLineConv v k f) 2 volume)^2 ≤144^2*(eLpNorm f 2 volume)^2 := by
  rw [eLpNorm_two_square_eq,eLpNorm_two_square_eq]
  calc
    _ ≤ ∫⁻ x, (16*actualLineMax v f x)^2 := lintegral_mono (fun x=>by gcongr; exact lineConv_envelope_bound v hr hk hf x)
    _ = 256*∫⁻ x,(actualLineMax v f x)^2 := by
      simp_rw [mul_pow,show (16:ℝ≥0∞)^2=256 by norm_num]
      rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 256*(80*∫⁻ x,‖f x‖ₑ^2) := mul_le_mul_left' (actualLineMax_square_bound v hf) _
    _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num

lemma lineConv_envelope_eLpNorm_bound {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) :
    eLpNorm (actualLineConv v k f) 2 volume ≤144*eLpNorm f 2 volume := by
  have H := ENNReal.rpow_le_rpow (lineConv_envelope_sq_bound v hr hk hf) (show 0≤(1/2:ℝ) by norm_num)
  rw [← mul_pow] at H
  have Hhalf (a : ℝ≥0∞) : (a^2)^(1/2:ℝ)=a := by
    rw [← ENNReal.rpow_natCast a 2,← ENNReal.rpow_mul]
    norm_num
  simpa only [Hhalf] using H

lemma lineConv_envelope_memLp {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    MemLp (actualLineConv v k f) 2 volume :=
  ⟨(actualLineConv_measurable v hkM hf).aestronglyMeasurable,
   (lineConv_envelope_eLpNorm_bound v hr hk hf).trans_lt
     (ENNReal.mul_lt_top (by norm_num) hL.eLpNorm_lt_top)⟩

def envelopeConvLp {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    (f : ActualL2 n) : ActualL2 n :=
  (lineConv_envelope_memLp v hr hkM hk (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp
    (actualLineConv v k f)

lemma envelopeConvLp_ae {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    (f : ActualL2 n) : (envelopeConvLp v hr hkM hk f : DVec n→ℂ)=ᵐ[volume] actualLineConv v k f :=
  (lineConv_envelope_memLp v hr hkM hk (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp

lemma envelopeConvLp_norm {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    (f : ActualL2 n) : ‖envelopeConvLp v hr hkM hk f‖≤144*‖f‖ := by
  rw [envelopeConvLp,Lp.norm_toLp,Lp.norm_def]
  have H := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_lt_top f).ne)
    (lineConv_envelope_eLpNorm_bound v hr hk (Lp.stronglyMeasurable f).measurable)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using H

lemma envelopeConvLp_sub {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    (f g : ActualL2 n) : envelopeConvLp v hr hkM hk (f-g) =
      envelopeConvLp v hr hkM hk f-envelopeConvLp v hr hkM hk g := by
  apply Lp.ext
  have hfg := actualLineConv_congr_ae v k (Lp.stronglyMeasurable (f-g)).measurable
    ((Lp.stronglyMeasurable f).measurable.sub (Lp.stronglyMeasurable g).measurable) (Lp.coeFn_sub f g)
  filter_upwards [envelopeConvLp_ae v hr hkM hk (f-g), envelopeConvLp_ae v hr hkM hk f,
    envelopeConvLp_ae v hr hkM hk g, Lp.coeFn_sub (envelopeConvLp v hr hkM hk f) (envelopeConvLp v hr hkM hk g),
    hfg, lineConv_envelope_integrable_ae v hr hkM hk (Lp.stronglyMeasurable f).measurable (Lp.memLp f),
    lineConv_envelope_integrable_ae v hr hkM hk (Lp.stronglyMeasurable g).measurable (Lp.memLp g)]
    with x h1 h2 h3 h4 h5 hi hj
  rw [h1,h5,h4,Pi.sub_apply,h2,h3,actualLineConv,actualLineConv,actualLineConv]
  simp_rw [mul_sub]
  exact integral_sub hi hj

lemma envelopeConvLp_continuous {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t) :
    Continuous (envelopeConvLp (n:=n) v hr hkM hk) := by
  apply (show LipschitzWith (144:NNReal) (envelopeConvLp v hr hkM hk) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [dist_eq_norm,dist_eq_norm,← envelopeConvLp_sub]
  exact envelopeConvLp_norm v hr hkM hk (f-g)

lemma actualFourierMultiplier_continuous {n : ℕ} (m : ActualSymbol n) :
    Continuous (actualFourierMultiplier m) :=
  ((actualFourierMultiplierLM m).mkContinuous m.C (actualFourierMultiplier_norm_le m)).continuous

lemma actualFourierMultiplier_congr {n : ℕ} {m m' : ActualSymbol n}
    (h : ∀ ξ,m.m ξ=m'.m ξ) (f : ActualL2 n) :
    actualFourierMultiplier m f=actualFourierMultiplier m' f := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae m f,actualFourierMultiplier_freq_ae m' f] with ξ h1 h2
  rw [h1,h2,h ξ]

/-- True physical positive Poisson convolution of every actual L² input equals
its completed Fourier multiplier; no Schwartz-only density assumption left. -/
theorem envelopeConvLp_eq_multiplier {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hkI : Integrable k)
    (hk : ∀ t, ‖k t‖≤poissonEnvelope r t) (u : ActualL2 n) :
    envelopeConvLp v hr hkM hk u = actualFourierMultiplier (lineConvSymbol v k hkI) u := by
  refine (actualSchwartz_dense (n:=n)).induction_on (p:=fun u=>envelopeConvLp v hr hkM hk u=actualFourierMultiplier (lineConvSymbol v k hkI) u) u ?_ ?_
  · exact isClosed_eq (envelopeConvLp_continuous v hr hkM hk)
      (actualFourierMultiplier_continuous _)
  · intro f
    change envelopeConvLp v hr hkM hk (schwartzEmbed n f)=actualFourierMultiplier (lineConvSymbol v k hkI) (schwartzEmbed n f)
    rw [← actualLineConv_eq_multiplier v hkI hkM f]
    apply Lp.ext
    exact (envelopeConvLp_ae v hr hkM hk _).trans
      ((actualLineConv_congr_ae v k (Lp.stronglyMeasurable (schwartzEmbed n f)).measurable
      f.continuous.measurable (f.coeFn_toLp 2 volume)).trans
      (actualLineConv_memLp v hkI hkM f).coeFn_toLp.symm)

end
end R411
