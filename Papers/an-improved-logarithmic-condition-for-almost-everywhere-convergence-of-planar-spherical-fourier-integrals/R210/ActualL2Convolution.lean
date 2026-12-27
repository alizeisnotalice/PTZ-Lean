import R210.ActualKernelBessel
import R210.ActualSpectrumConvolution
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def kernelPairSpectrum (s:Spectrum) (x:Plane):Spectrum:=⟨
  fun ξ=>star (s ξ)*Complex.exp (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I),
  (continuous_star.measurable.comp s.meas).mul (by fun_prop),
  by
    apply s.int.norm.mono' (by
      exact ((continuous_star.measurable.comp s.meas).mul (show Measurable (fun ξ:Plane=>Complex.exp (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I)) from by fun_prop)).aestronglyMeasurable)
    filter_upwards with ξ
    simp [norm_mul,Complex.norm_exp],
  by
    obtain ⟨B,hB⟩:=s.bound
    exact ⟨B,fun ξ=>by simpa [norm_mul,Complex.norm_exp] using hB ξ⟩⟩

lemma kernelPair_inverse (s:Spectrum) (x y:Plane):
    (kernelPairSpectrum s x).inverse y=star (s.inverse (x-y)):=by
  unfold Spectrum.inverse
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  change _=(starRingEnd ℂ) (∫ v:Plane,Complex.exp (↑(2*Real.pi*inner ℝ v (x-y))*Complex.I) • s v)
  rw [←integral_conj]
  congr 1;funext ξ
  change Complex.exp (↑(2*Real.pi*inner ℝ ξ y)*Complex.I)*
      (star (s ξ)*Complex.exp (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I))=
    star (Complex.exp (↑(2*Real.pi*inner ℝ ξ (x-y))*Complex.I)*s ξ)
  rw [star_mul,inner_sub_right,←mul_assoc, mul_comm _ (star (s ξ)),mul_assoc,←Complex.exp_add]
  change _=star (s ξ)*(starRingEnd ℂ) (Complex.exp _)
  rw [←Complex.exp_conj]
  congr 2
  push_cast
  simp [map_ofNat]
  ring

/-- Genuine convolution realization of a bounded compact multiplier on
the full actual L² space, via Plancherel pairing. -/
theorem actual_L2_convolution (s:Spectrum) (g:L2) (x:Plane) :
    pointwiseT s.symbol g x=∫ y,s.inverse (x-y)*g y:=by
  let t:=kernelPairSpectrum s x
  calc
    _=inner ℂ (F t.l2) (F g):=by
      unfold pointwiseT
      rw [Real.fourierIntegralInv_eq',L2.inner_def,show F t.l2=t.mem2.toLp t.fn from F.apply_symm_apply _]
      apply integral_congr_ae
      filter_upwards [t.mem2.coeFn_toLp] with ξ hξ
      rw [RCLike.inner_apply,hξ]
      change Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*(s ξ*F g ξ)=F g ξ*star (t ξ)
      change _=F g ξ*star (star (s ξ)*Complex.exp (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I))
      rw [star_mul,star_star]
      change _=F g ξ*((starRingEnd ℂ) (Complex.exp _)*s ξ)
      rw [←Complex.exp_conj]
      have H:(starRingEnd ℂ) (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I:ℂ)=↑(2*Real.pi*inner ℝ ξ x)*Complex.I:=by simp [map_ofNat] <;> ring
      rw [H];ring
    _=inner ℂ t.l2 g:=F.inner_map_map _ _
    _=_:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [t.inverse_ae] with y hy
      rw [RCLike.inner_apply,←hy]
      change g y*star ((kernelPairSpectrum s x).inverse y)=_
      rw [kernelPair_inverse,star_star,mul_comm]

lemma kernel_convolution_mem (s:Spectrum) (f:Plane→ℂ) (hF:MemLp f 2 volume) (x:Plane):
    Integrable (fun y=>s.inverse (x-y)*f y):=by
  let t:=kernelPairSpectrum s x
  have ht:MemLp (fun y=>s.inverse (x-y)) 2 volume:=by
    apply t.inverse_mem2.mono
    · exact (s.inverse_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      rw [show t.inverse y=star (s.inverse (x-y)) from kernelPair_inverse s x y]
      simp
  exact ht.integrable_mul hF

lemma actual_L2_convolution_rep (s:Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume) (x:Plane):
    pointwiseT s.symbol (hf.toLp f) x=∫ y,s.inverse (x-y)*f y:=by
  rw [actual_L2_convolution]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

end
end R210.Actual
