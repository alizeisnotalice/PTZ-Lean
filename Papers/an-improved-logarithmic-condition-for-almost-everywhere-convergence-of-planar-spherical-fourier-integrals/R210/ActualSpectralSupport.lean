import R210.ActualMultiplier
import R248.ActualConvolution
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def CompactFrequency (m:Symbol):Prop:=∃ R:ℝ,∀ ξ,ξ∉closedBall (0:Plane) R→m ξ=0

lemma integrable_of_support_ball {f:Plane→ℂ} (hf:MemLp f 2 volume)
    {R:ℝ} (hR:∀ ξ,ξ∉closedBall (0:Plane) R→f ξ=0):Integrable f:=by
  let K:=closedBall (0:Plane) R
  haveI : IsFiniteMeasure (volume.restrict K):=⟨by simpa [K] using (isCompact_closedBall (0:Plane) R).measure_lt_top (μ:=(volume:Measure Plane))⟩
  have H:MemLp f 2 (volume.restrict K):=hf.mono_measure Measure.restrict_le_self
  have H1:IntegrableOn f K:=memLp_one_iff_integrable.mp (H.mono_exponent (by norm_num))
  have h:K.indicator f=f:=by funext ξ;by_cases hx:ξ∈K;simp [hx];rw [indicator_of_notMem hx,hR ξ hx]
  rw [←h,integrable_indicator_iff measurableSet_closedBall]
  exact H1

def pointwiseT (m:Symbol) (f:L2) (x:Plane):ℂ:=
  𝓕⁻ (fun ξ=>m ξ*F f ξ) x

theorem compact_frequency_integrable (m:Symbol) (hm:CompactFrequency m) (f:L2):
    Integrable (fun ξ=>m ξ*F f ξ):=by
  obtain ⟨R,h⟩:=hm
  exact integrable_of_support_ball (frequency_mem m (F f)) (fun ξ hξ=>by rw [h ξ hξ,zero_mul])

theorem pointwiseT_continuous (m:Symbol) (hm:CompactFrequency m) (f:L2):Continuous (pointwiseT m f):=
  R493.fupInverse_continuous (compact_frequency_integrable m hm f)

theorem pointwiseT_ae (m:Symbol) (hm:CompactFrequency m) (f:L2):
    pointwiseT m f=ᵐ[volume] T m f:=
  R493.fupInverse_ae (compact_frequency_integrable m hm f) (frequency_mem m (F f))

theorem pointwiseT_bound (m:Symbol) (hm:CompactFrequency m) (f:L2) (x:Plane):
    ‖pointwiseT m f x‖≤∫ ξ,‖m ξ*F f ξ‖:=by
  unfold pointwiseT
  rw [Real.fourierIntegralInv_eq']
  apply norm_integral_le_of_norm_le (compact_frequency_integrable m hm f).norm
  filter_upwards with ξ
  simp [norm_smul,Complex.norm_exp]

lemma bandlimited_Lp4 {g:Plane→ℂ} (hG:MemLp g 2 volume) {C:ℝ} (hC:∀ x,‖g x‖≤C):
    MemLp g 4 volume:=by
  have htop:=memLp_top_of_bound hG.aestronglyMeasurable C (Eventually.of_forall hC)
  have hi:MemLp (g*g) 2 volume:=hG.mul htop
  have hsq:MemLp (fun x=>‖g x‖^(2:ℝ)) 2 volume:=by
    have H:=hi.norm
    convert H using 1
    funext x
    simp [Real.rpow_two,Pi.mul_apply,norm_mul,pow_two]
  refine ⟨hG.aestronglyMeasurable,?_⟩
  -- use exact rpow formula, with exponent four
  have he:eLpNorm (fun x=>‖g x‖^(2:ℝ)) 2 volume=(eLpNorm g 4 volume)^(2:ℝ):=by
    convert (eLpNorm_norm_rpow g (p:=2) (q:=2) (μ:=(volume:Measure Plane)) (by norm_num :0<(2:ℝ))) using 1 <;> norm_num
  have H:=hsq.eLpNorm_lt_top
  rw [he] at H
  exact lt_top_iff_ne_top.mpr (fun htop'=>by rw [htop'] at H; simp at H)

theorem pointwiseT_Lp4 (m:Symbol) (hm:CompactFrequency m) (f:L2):
    MemLp (pointwiseT m f) 4 volume:=
  bandlimited_Lp4 ((Lp.memLp (T m f)).ae_eq (pointwiseT_ae m hm f).symm) (pointwiseT_bound m hm f)

lemma inverse_translate (w:Plane→ℂ) (x z:Plane):
    𝓕⁻ w (x-z)=𝓕⁻ (fun ξ=>Complex.exp ((↑(-2*Real.pi*inner ℝ ξ z):ℂ)*Complex.I)*w ξ) x:=by
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  congr 1
  funext ξ
  simp only [smul_eq_mul,inner_sub_right]
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

lemma actual_inv_conj (w:Plane→ℂ) (x:Plane):
    star (𝓕⁻ w x)=𝓕⁻ (fun ξ=>star (w (-ξ))) x:=by
  rw [←R493.actual_fourier_conj_inverse,Real.fourierIntegral_eq',Real.fourierIntegralInv_eq']
  rw [←integral_neg_eq_self (fun ξ:Plane=>Complex.exp ((↑(2*Real.pi*inner ℝ ξ x):ℂ)*Complex.I) • star (w (-ξ)))]
  congr 1
  funext ξ
  rw [inner_neg_left,neg_neg]
  congr 2
  push_cast
  ring

/-- Actual inverse Fourier transform of an L¹ convolution using the true
Fubini Fourier convolution identity (not a support assumption). -/
lemma inverse_convolution {w z:Plane→ℂ} (hw:Integrable w) (hwM:Measurable w)
    (hz:Integrable z) (hzM:Measurable z) (x:Plane):
    𝓕⁻ (R248.Actual.convolution w z) x=(𝓕⁻ w x)*(𝓕⁻ z x):=by
  have hfun (g:Plane→ℂ):𝓕⁻ g x=𝓕 g (-x):=by
    rw [Real.fourierIntegralInv_eq',Real.fourierIntegral_eq']
    congr 1
    funext ξ
    rw [inner_neg_right]
    congr 2
    push_cast
    ring
  rw [hfun,hfun,hfun,R248.Actual.convolution_fourier hw hwM hz hzM]

end
end R210.Actual
