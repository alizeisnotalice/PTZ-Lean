import R210.ActualBand
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def Spectrum.symbol (s:Spectrum):Symbol:=⟨s.fn,s.meas,s.bound⟩

lemma Spectrum.fourier_inverse_ae (s:Spectrum) (hs:Integrable s.inverse):
    𝓕 s.inverse=ᵐ[volume] s.fn:=by
  have H:=R248.Actual.actualFourier_forward_ae hs s.inverse_mem2
  have E:s.inverse_mem2.toLp s.inverse=s.l2:=by
    apply Lp.ext
    exact s.inverse_mem2.coeFn_toLp.trans s.inverse_ae
  rw [E,show F s.l2=s.mem2.toLp s.fn from F.apply_symm_apply _] at H
  exact H.trans s.mem2.coeFn_toLp

lemma Spectrum.inverse_apply_convolution (a s:Spectrum) (ha:Integrable a.inverse) (x:Plane):
    (s.apply a.symbol).inverse x=∫ z,a.inverse z*s.inverse (x-z):=by
  let E:Plane→Plane→ℂ:=fun z ξ=>a.inverse z*(Complex.exp (↑(2*Real.pi*inner ℝ ξ (x-z))*Complex.I)*s ξ)
  have hEm:Measurable (Function.uncurry E):=by
    unfold E Function.uncurry
    exact (a.inverse_continuous.measurable.comp measurable_fst).mul
      ((show Continuous (fun p:Plane×Plane=>Complex.exp (↑(2*Real.pi*inner ℝ p.2 (x-p.1))*Complex.I)) from by fun_prop).measurable.mul
        (s.meas.comp measurable_snd))
  have hEn:∀ z ξ,‖E z ξ‖=‖a.inverse z‖*‖s ξ‖:=by
    intro z ξ
    unfold E
    rw [norm_mul,norm_mul,Complex.norm_exp]
    simp
  have hEi:Integrable (Function.uncurry E) (volume.prod volume):=by
    apply (integrable_prod_iff hEm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun z=>by
        apply (s.int.norm.const_mul ‖a.inverse z‖).mono'
          (hEm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        exact Eventually.of_forall (fun ξ=>le_of_eq (hEn z ξ))
    · have he:(fun z:Plane=>∫ ξ,‖E z ξ‖)=(fun z=>‖a.inverse z‖*(∫ ξ,‖s ξ‖)):=by
        funext z; simp_rw [hEn,integral_const_mul]
      change Integrable (fun z=>∫ ξ,‖E z ξ‖)
      rw [he];exact ha.norm.mul_const _
  have hF:∀ ξ,∫ z,E z ξ=Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*s ξ*(𝓕 a.inverse ξ):=by
    intro ξ
    rw [Real.fourierIntegral_eq']
    simp only [smul_eq_mul]
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold E
    rw [inner_sub_right]
    simp only [real_inner_comm z ξ]
    have he:((↑(2*Real.pi*(inner ℝ ξ x-inner ℝ z ξ)):ℂ)*Complex.I)=
      (↑(2*Real.pi*inner ℝ ξ x):ℂ)*Complex.I+(↑(-2*Real.pi*inner ℝ z ξ):ℂ)*Complex.I:=by push_cast;ring
    rw [he,Complex.exp_add];ring
  calc
    _ = ∫ ξ,Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*s ξ*(𝓕 a.inverse ξ):=by
      unfold Spectrum.inverse
      rw [Real.fourierIntegralInv_eq']
      apply integral_congr_ae
      filter_upwards [Spectrum.fourier_inverse_ae a ha] with ξ hξ
      simp only [smul_eq_mul]
      change _*(a ξ*s ξ)=_
      unfold Spectrum.inverse at hξ
      rw [hξ];ring
    _ = ∫ ξ,∫ z,E z ξ:=by simp_rw [hF]
    _ = ∫ z,∫ ξ,E z ξ:=integral_integral_swap hEi |>.symm
    _ = _:=by
      congr 1
      funext z
      unfold E
      rw [integral_const_mul]
      congr 1
      unfold Spectrum.inverse
      rw [Real.fourierIntegralInv_eq']
      rfl

/-- Exact translation of spectra is physical modulation; in particular the
modulation does not alter pointwise absolute values or mixed square profiles. -/
def Spectrum.translate (s:Spectrum) (c:Plane):Spectrum:=⟨fun ξ=>s (ξ-c),s.meas.comp (by fun_prop),s.int.comp_sub_right c,
    by obtain ⟨B,hB⟩:=s.bound;exact ⟨B,fun ξ=>hB (ξ-c)⟩⟩
lemma Spectrum.inverse_translate (s:Spectrum) (c x:Plane):
    (s.translate c).inverse x=Complex.exp (↑(2*Real.pi*inner ℝ c x)*Complex.I)*s.inverse x:=by
  unfold Spectrum.inverse
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  simp only [smul_eq_mul]
  rw [←integral_add_right_eq_self (fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*s.translate c ξ) c,
    ←integral_const_mul]
  congr 1
  funext ξ
  change Complex.exp (↑(2*Real.pi*inner ℝ (ξ+c) x)*Complex.I)*s (ξ+c-c)=_
  rw [add_sub_cancel_right,inner_add_left]
  have E:(↑(2*Real.pi*(inner ℝ ξ x+inner ℝ c x)):ℂ)*Complex.I=
      (↑(2*Real.pi*inner ℝ ξ x):ℂ)*Complex.I+(↑(2*Real.pi*inner ℝ c x):ℂ)*Complex.I:=by push_cast;ring
  rw [E,Complex.exp_add];ring

lemma Spectrum.inverse_translate_norm (s:Spectrum) (c x:Plane):‖(s.translate c).inverse x‖=‖s.inverse x‖:=by
  rw [Spectrum.inverse_translate,norm_mul,Complex.norm_exp]
  simp

end
end R210.Actual
