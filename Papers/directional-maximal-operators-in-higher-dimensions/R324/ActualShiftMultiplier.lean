import R324.ActualSchwartzFourier
namespace R324
open MeasureTheory Filter Set Complex Real
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace Complex ComplexConjugate SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][MeasurableSpace V][BorelSpace V]
  [FiniteDimensional ℝ V]
variable {P:Type*}[MeasurableSpace P]

def shiftConvolution (ν:Measure P)(h:P→ℂ)(z:P→V)(f:V→ℂ)(x:V):ℂ:=
  ∫p,h p*f (x-z p) ∂ν

def shiftMultiplier (ν:Measure P)(h:P→ℂ)(z:P→V)(w:V):ℂ:=
  ∫p,h p*cexp (↑(-2*π*⟪z p,w⟫)*I) ∂ν

lemma shiftConvolution_pair_integrable (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hmf:Measurable f)(hf:Integrable f):
    Integrable (fun p:P×V=>h p.1*f (p.2-z p.1)) (ν.prod volume):=by
  have hm:Measurable (fun p:P×V=>h p.1*f (p.2-z p.1)):=
    (hmh.comp measurable_fst).mul (hmf.comp (measurable_snd.sub (hmz.comp measurable_fst)))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun p=>(hf.comp_sub_right (z p)).const_mul (h p)),?_⟩
  change Integrable (fun p=>∫y:V,‖h p*f (y-z p)‖) ν
  have he:∀p:P,(∫y:V,‖h p*f (y-z p)‖)=‖h p‖*(∫y:V,‖f y‖):=by
    intro p
    simp only [norm_mul,integral_const_mul]
    rw [show (∫y:V,‖f (y-z p)‖)=∫y:V,‖f y‖ from integral_sub_right_eq_self (fun y=>‖f y‖) (z p)]
  simp_rw [he]
  exact hh.norm.mul_const _

lemma shiftConvolution_integrable (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hmf:Measurable f)(hf:Integrable f):
    Integrable (shiftConvolution ν h z f):=
  (shiftConvolution_pair_integrable ν hmh hh hmz hmf hf).integral_prod_right

lemma shiftConvolution_bound (ν:Measure P)(h:P→ℂ)(z:P→V)(f:V→ℂ)
    (hh:Integrable h ν)(hmz:Measurable z)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:V):
    ‖shiftConvolution ν h z f x‖≤M*(∫p,‖h p‖ ∂ν):=by
  unfold shiftConvolution
  have hI:Integrable (fun p=>h p*f (x-z p)) ν:=by
    simpa only [mul_comm] using hh.bdd_mul (hmf.comp (measurable_const.sub hmz)).aestronglyMeasurable
      ⟨M,fun p=>hM _⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono hI.norm (hh.norm.const_mul M)
  intro p
  change ‖h p*f (x-z p)‖≤M*‖h p‖
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

lemma shiftConvolution_continuous (ν:Measure P){h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hh:Integrable h ν)(hmz:Measurable z)(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖≤M):
    Continuous (shiftConvolution ν h z f):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (hh.norm.mul_const M)
  · exact Eventually.of_forall (fun p=>((hf.continuousAt.comp (continuousAt_id.sub continuousAt_const)).const_mul _))
  · filter_upwards with y
    exact hh.aestronglyMeasurable.mul (hf.measurable.comp (measurable_const.sub hmz)).aestronglyMeasurable
  · filter_upwards with y
    exact Eventually.of_forall (fun p=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

lemma shiftMultiplier_measurable (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}
    (hmh:Measurable h)(hmz:Measurable z):Measurable (shiftMultiplier ν h z):=by
  have hInner:Measurable (fun p:V×P=>⟪z p.2,p.1⟫):=
    continuous_inner.measurable.comp ((hmz.comp measurable_snd).prodMk measurable_fst)
  have hReal:Measurable (fun p:V×P=>-2*π*⟪z p.2,p.1⟫):=measurable_const.mul hInner
  have hComplex:Measurable (fun p:V×P=>(((-2*π*⟪z p.2,p.1⟫):ℝ):ℂ)*I):=
    (Complex.continuous_ofReal.measurable.comp hReal).mul_const I
  have H:Measurable (fun p:V×P=>h p.2*cexp (↑(-2*π*⟪z p.2,p.1⟫)*I)):=
    (hmh.comp measurable_snd).mul (continuous_exp.measurable.comp hComplex)
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

lemma shiftMultiplier_bound (ν:Measure P){h:P→ℂ}{z:P→V}(w:V):
    ‖shiftMultiplier ν h z w‖≤∫p,‖h p‖ ∂ν:=by
  unfold shiftMultiplier
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun p=>by
    change ‖h p*cexp (↑(-2*π*⟪z p,w⟫)*I)‖=‖h p‖
    rw [norm_mul,Complex.norm_exp];simp))

/-- Literal Euclidean Fourier multiplier identity for averages of
translated functions against an arbitrary integrable complex weight.
All parameter integrability, Fubini and Haar change of variable explicit. -/
theorem actual_shiftConvolution_fourier (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hmf:Measurable f)(hf:Integrable f)(w:V):
    𝓕 (shiftConvolution ν h z f) w=shiftMultiplier ν h z w*𝓕 f w:=by
  let E:V→ℂ:=fun x=>cexp (↑(-2*π*⟪x,w⟫)*I)
  have hE:Continuous E:=by fun_prop
  have hEn:∀x,‖E x‖=1:=by intro x;unfold E;rw [Complex.norm_exp];simp
  have hEa:∀x y,E (x+y)=E x*E y:=by
    intro x y
    unfold E
    rw [←Complex.exp_add,inner_add_left]
    congr 1
    push_cast
    ring
  rw [Real.fourierIntegral_eq']
  change (∫x,E x*(∫p,h p*f (x-z p) ∂ν))=shiftMultiplier ν h z w*𝓕 f w
  simp_rw [←integral_const_mul]
  have hI:Integrable (fun p:P×V=>E p.2*(h p.1*f (p.2-z p.1))) (ν.prod volume):=by
    simpa only [mul_comm] using (shiftConvolution_pair_integrable ν hmh hh hmz hmf hf).bdd_mul
      (hE.measurable.comp measurable_snd).aestronglyMeasurable ⟨1,fun p=>le_of_eq (hEn _)⟩
  rw [←integral_prod_symm _ hI,integral_prod _ hI]
  have he:∀p,(∫x,E x*(h p*f (x-z p)))=h p*E (z p)*𝓕 f w:=by
    intro p
    calc
      _=∫x:V,E (x+z p)*(h p*f ((x+z p)-z p)):= (integral_add_right_eq_self _ _).symm
      _=∫x:V,(h p*E (z p))*(E x*f x):=by
        apply integral_congr_ae (Eventually.of_forall _)
        intro x
        rw [add_sub_cancel_right,hEa]
        ring
      _=_:=by rw [integral_const_mul,Real.fourierIntegral_eq'];rfl
  simp_rw [he,integral_mul_const]
  rfl

/-- Exact L² identity for a bounded continuous input with integrable
Fourier transform under a genuine finite translation receiver. -/
theorem actual_shiftConvolution_L2 (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hf:Integrable f)(hfc:Continuous f)
    (hF:Integrable (𝓕 f))(hBound:∃M:ℝ,∀x,‖f x‖≤M):
    (∫x,‖shiftConvolution ν h z f x‖^2)=∫w,‖shiftMultiplier ν h z w‖^2*‖𝓕 f w‖^2:=by
  obtain ⟨M,hM⟩:=hBound
  have hA:Integrable (shiftConvolution ν h z f):=shiftConvolution_integrable ν hmh hh hmz hfc.measurable hf
  have hAc:Continuous (shiftConvolution ν h z f):=shiftConvolution_continuous ν hh hmz hfc hM
  have hAB:∃B:ℝ,∀x,‖shiftConvolution ν h z f x‖≤B:=
    ⟨M*(∫p,‖h p‖ ∂ν),shiftConvolution_bound ν h z f hh hmz hfc.measurable hM⟩
  have hEq:∀w,𝓕 (shiftConvolution ν h z f) w=shiftMultiplier ν h z w*𝓕 f w:=
    actual_shiftConvolution_fourier ν hmh hh hmz hfc.measurable hf
  have hAf:Integrable (𝓕 (shiftConvolution ν h z f)):=by
    change Integrable (fun w=>𝓕 (shiftConvolution ν h z f) w)
    simp_rw [hEq]
    exact hF.bdd_mul (shiftMultiplier_measurable ν hmh hmz).aestronglyMeasurable ⟨_,shiftMultiplier_bound ν⟩
  have hP:=(actual_fourier_parseval_L2 hA hAf hAc hAB).symm
  simpa only [hEq,norm_mul,mul_pow] using hP
end
end R324
