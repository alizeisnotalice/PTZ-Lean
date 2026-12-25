import R210.ActualLpCompletionTools
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def freqBump : ContDiffBump (0:Plane):=⟨1,2,by norm_num,by norm_num⟩
def freqCutoff : 𝓢(Plane,ℂ):=
  R493.actualSchwartzOfCompact (fun ξ=>↑(freqBump ξ)) (Complex.ofRealCLM.contDiff.comp freqBump.contDiff)
    (by
      apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 2)
      intro x hx
      change (freqBump x:ℂ)=0
      rw [freqBump.zero_of_le_dist (le_of_lt (lt_of_not_ge hx)),Complex.ofReal_zero])

lemma freqCutoff_apply (ξ:Plane):freqCutoff ξ=↑(freqBump ξ):=rfl

lemma freqCutoff_one (ξ:Plane) (hξ:ξ∈closedBall (0:Plane) 1):freqCutoff ξ=1:=by
  rw [freqCutoff_apply,freqBump.one_of_mem_closedBall hξ,Complex.ofReal_one]

lemma freqCutoff_bound (ξ:Plane):‖freqCutoff ξ‖≤1:=by
  rw [freqCutoff_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg freqBump.nonneg]
  exact freqBump.le_one

lemma freqCutoff_support (ξ:Plane) (hξ:ξ∉closedBall (0:Plane) 2):freqCutoff ξ=0:=by
  rw [freqCutoff_apply,freqBump.zero_of_le_dist (le_of_lt (lt_of_not_ge hξ)),Complex.ofReal_zero]

lemma fourier_integrable_bound {f:Plane→ℂ} (hf:Integrable f) (ξ:Plane):
    ‖𝓕 f ξ‖≤∫ y,‖f y‖:=by
  rw [Real.fourierIntegral_eq']
  apply norm_integral_le_of_norm_le hf.norm
  filter_upwards with y
  simp [norm_smul,Complex.norm_exp]

def cutPhysicalSpectrum (f:Plane→ℂ) (hf:Integrable f):Spectrum:=by
  let a:=freqCutoff
  have hfC:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous (L:=innerₗ Plane)
    Real.continuous_fourierChar continuous_inner hf
  refine ⟨fun ξ=>a ξ*𝓕 f ξ,a.continuous.measurable.mul hfC.measurable,?_,?_⟩
  · have hInt:Integrable (⇑a) volume:=a.integrable
    simpa only [mul_comm] using hInt.bdd_mul' hfC.measurable.aestronglyMeasurable (Eventually.of_forall (fourier_integrable_bound hf))
  · refine ⟨∫ y,‖f y‖,?_⟩
    intro ξ
    rw [norm_mul]
    exact (mul_le_mul (freqCutoff_bound ξ) (fourier_integrable_bound hf ξ) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

lemma cutPhysicalSpectrum_inverse {f:Plane→ℂ} (hf:Integrable f) (hf2:MemLp f 2 volume) (x:Plane):
    (cutPhysicalSpectrum f hf).inverse x=packetConv (spectrumOfSchwartz freqCutoff) f x:=by
  unfold packetConv
  rw [←actual_L2_convolution_rep (spectrumOfSchwartz freqCutoff) hf2]
  unfold pointwiseT Spectrum.inverse
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  apply integral_congr_ae
  filter_upwards [R248.Actual.actualFourier_forward_ae hf hf2] with ξ hξ
  change _ • (freqCutoff ξ*𝓕 f ξ)=_ • (freqCutoff ξ*F (hf2.toLp f) ξ)
  rw [hξ]

lemma cutPhysical_polygon_eq {f:Plane→ℂ} (hf:Integrable f) (hf2:MemLp f 2 volume)
    {N:ℕ} (hN:3≤N) (α:ℝ):
    T (polygonSymbol N α) (hf2.toLp f)=T (polygonSymbol N α) (cutPhysicalSpectrum f hf).l2:=by
  apply F.injective
  rw [T_fourier,T_fourier,show F (cutPhysicalSpectrum f hf).l2=(cutPhysicalSpectrum f hf).mem2.toLp _ from F.apply_symm_apply _]
  apply Lp.ext
  filter_upwards [frequency_ae (polygonSymbol N α) (F (hf2.toLp f)),
    frequency_ae (polygonSymbol N α) ((cutPhysicalSpectrum f hf).mem2.toLp _),
    R248.Actual.actualFourier_forward_ae hf hf2,(cutPhysicalSpectrum f hf).mem2.coeFn_toLp] with ξ h1 h2 h3 h4
  rw [h1,h2,h4,←h3]
  change polygonSymbol N α ξ*𝓕 f ξ=polygonSymbol N α ξ*(freqCutoff ξ*𝓕 f ξ)
  by_cases h:ξ∈polygon N α
  · rw [freqCutoff_one ξ (polygon_subset_disk hN α h),one_mul]
  · simp [polygonSymbol,h]

theorem cutPhysical_fourth :
    ∃ K:ℝ,0<K∧∀ (f:Plane→ℂ) (hf:Integrable f),MemLp f 2 volume→MemLp f 4 volume→
      (∫ x,‖(cutPhysicalSpectrum f hf).inverse x‖^4)≤K*(∫ x,‖f x‖^4):=by
  let a:=freqCutoff
  let B:ℝ:=1+∫ z:Plane,‖(spectrumOfSchwartz a).inverse z‖
  have hB0:0≤∫ z:Plane,‖(spectrumOfSchwartz a).inverse z‖:=integral_nonneg fun _=>norm_nonneg _
  have hB:0<B:=by unfold B;linarith
  let K:=32*B^2
  refine ⟨K,by unfold K;positivity,?_⟩
  intro f hf hf2 hf4
  let p:=fun (_:Unit) (_:Unit)=>spectrumOfSchwartz a
  have hSpec:∀ ξ,∑ i:Unit,∑ j:Unit,‖p i j ξ‖^2≤(1:ℝ)^2:=by
    intro ξ;simp [p,spectrumOfSchwartz];exact freqCutoff_bound ξ
  have hTop:∀ i:Unit,∀ c:Unit→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(p i j).inverse z)∧(∫ z,‖∑ j,c j*(p i j).inverse z‖)≤B:=by
    intro i c hc
    have hc1:‖c ()‖≤1:=by simp at hc;nlinarith [norm_nonneg (c ())]
    refine ⟨schwartz_kernel_sum_integrable (fun _=>a) c,?_⟩
    simp [p,norm_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right hc1 hB0).trans (by unfold B;linarith)
  -- Use a genuine measurable representative of the given L² function.
  let g:=hf2.aestronglyMeasurable.mk f
  have hfg:g=ᵐ[volume] f:=hf2.aestronglyMeasurable.ae_eq_mk.symm
  have hg2:=hf2.ae_eq hfg.symm
  have hgM:Measurable g:=hf2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have H:=actual_mixed_packet_fourth p (A:=1) (B:=B) (by norm_num) hB hSpec hTop g hgM hg2
  have he:∀ x,packetSq (p ()) g x^4=‖(cutPhysicalSpectrum f hf).inverse x‖^4:=by
    intro x
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,packetSq_sq]
    simp only [Fintype.sum_unique]
    rw [cutPhysicalSpectrum_inverse hf hf2]
    have HE:packetConv (p () ()) g x=packetConv (spectrumOfSchwartz a) f x:=by
      unfold packetConv
      exact integral_congr_ae (by filter_upwards [hfg] with y hy;rw [hy])
    rw [HE,←pow_mul]
  simp_rw [he] at H
  simp only [Fintype.sum_unique,one_pow,mul_one] at H
  have H0:(∫⁻ x,ENNReal.ofReal (‖g x‖^4))=∫⁻ x,ENNReal.ofReal (‖f x‖^4):=lintegral_congr_ae (by filter_upwards [hfg] with x hx;rw [hx])
  rw [H0,
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable (cutPhysicalSpectrum f hf).inverse_mem4) (fun x=>pow_nonneg (norm_nonneg _) _),
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable hf4) (fun x=>pow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_mul (by positivity:0≤32*B^2)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _))).mp H

end
end R210.Actual
