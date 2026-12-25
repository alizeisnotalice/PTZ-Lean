import R210.ActualBand
import R210.HalfSpace
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def hilbert (θ:ℝ):Symbol:=⟨fun ξ=>R210.hilbertSymbol (coord θ ξ),
  measurable_const.mul (Complex.measurable_ofReal.comp (sign_measurable.comp (coord_continuous θ).measurable)),
  ⟨1,fun ξ=>hilbertSymbol_norm_le _⟩⟩

lemma coord_add (θ:ℝ) (x y:Plane):coord θ (x+y)=coord θ x+coord θ y:=by unfold coord;simp;ring
lemma coord_sub (θ:ℝ) (x y:Plane):coord θ (x-y)=coord θ x-coord θ y:=by unfold coord;simp;ring
lemma coord_neg (θ:ℝ) (x:Plane):coord θ (-x)= -coord θ x:=by unfold coord;simp;ring

lemma normal_nonzero (θ:ℝ):normal θ≠0:=by
  intro h
  have h0:=congrArg (fun x:Plane=>x 0) h
  have h1:=congrArg (fun x:Plane=>x 1) h
  simp [normal] at h0 h1
  nlinarith [Real.cos_sq_add_sin_sq θ]

theorem coord_ne_zero_ae (θ:ℝ):∀ᵐ ξ ∂(volume:Measure Plane),coord θ ξ≠0:=by
  let B := (innerSL ℝ (normal θ)).toLinearMap
  have hker : LinearMap.ker B ≠ ⊤ := by
    intro h
    have hvk : normal θ ∈ LinearMap.ker B := h.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hvk
    change inner ℝ (normal θ) (normal θ) = 0 at hvk
    exact normal_nonzero θ ((inner_self_eq_zero).mp hvk)
  have hz := (volume : Measure Plane).addHaar_submodule (LinearMap.ker B) hker
  rw [ae_iff]
  have heq : {ξ : Plane | ¬coord θ ξ ≠ 0} = (LinearMap.ker B : Set Plane) := by
    ext ξ
    simp only [Set.mem_setOf_eq,not_ne_iff,SetLike.mem_coe,LinearMap.mem_ker]
    change coord θ ξ = 0 ↔ inner ℝ (normal θ) ξ = 0
    rw [normal_inner]
  rw [heq];exact hz

lemma coord_translate_ne_zero_ae (θ:ℝ) (z:Plane):∀ᵐ ξ ∂(volume:Measure Plane),coord θ (z-ξ)≠0:=by
  have H:MeasurePreserving (fun ξ:Plane=>z-ξ) volume volume:=
    by simpa [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left (volume:Measure Plane) z).comp (Measure.measurePreserving_neg (volume:Measure Plane))
  exact H.quasiMeasurePreserving.ae (coord_ne_zero_ae θ)

lemma hilbert_conj (θ:ℝ) (ξ:Plane):star (hilbert θ ξ)= -hilbert θ ξ:=by change star (R210.hilbertSymbol _)=_;simp [hilbert,R210.hilbertSymbol]

lemma sign_neg (s:ℝ):R210.realSign (-s)= -R210.realSign s:=by
  unfold R210.realSign
  split_ifs <;> linarith
lemma hilbert_neg (θ:ℝ) (ξ:Plane):hilbert θ (-ξ)= -hilbert θ ξ:=by
  change R210.hilbertSymbol (coord θ (-ξ))= -R210.hilbertSymbol (coord θ ξ)
  rw [coord_neg,R210.hilbertSymbol,R210.hilbertSymbol,sign_neg,Complex.ofReal_neg];ring

lemma Spectrum.reflect_hilbert (θ:ℝ) (s:Spectrum):
    (s.apply (hilbert θ)).reflectConj.fn=(s.reflectConj.apply (hilbert θ)).fn:=by
  funext ξ
  change star (hilbert θ (-ξ)*s (-ξ))=hilbert θ ξ*star (s (-ξ))
  rw [star_mul,hilbert_conj,hilbert_neg,neg_neg];ring

lemma cotlar_frequency (θ:ℝ) (s t:Spectrum) (z:Plane) (hz:coord θ z≠0):
    (s.apply (hilbert θ)).product (t.apply (hilbert θ)) z =
      s.product t z + hilbert θ z*(s.product (t.apply (hilbert θ)) z + (s.apply (hilbert θ)).product t z):=by
  let h:=hilbert θ
  have hi (a b:Spectrum):Integrable (fun ξ=>a ξ*b (z-ξ)):=by
    obtain ⟨C,hC⟩:=a.bound
    exact (b.int.comp_sub_left z).bdd_mul a.meas.aestronglyMeasurable ⟨C,hC⟩
  have hi1:=hi s t
  have hi2:=hi s (t.apply h)
  have hi3:=hi (s.apply h) t
  have hi4:=hi (s.apply h) (t.apply h)
  change (∫ ξ,(h ξ*s ξ)*(h (z-ξ)*t (z-ξ)))=
      (∫ ξ,s ξ*t (z-ξ))+h z*((∫ ξ,s ξ*(h (z-ξ)*t (z-ξ)))+(∫ ξ,(h ξ*s ξ)*t (z-ξ)))
  have h2:Integrable (fun ξ=>s ξ*(h (z-ξ)*t (z-ξ))):=hi2
  have h3:Integrable (fun ξ=>(h ξ*s ξ)*t (z-ξ)):=hi3
  rw [←integral_add h2 h3,←integral_const_mul]
  rw [←integral_add (f:=fun ξ=>s ξ*t (z-ξ)) (g:=fun ξ=>h z*(s ξ*(h (z-ξ)*t (z-ξ))+(h ξ*s ξ)*t (z-ξ))) hi1 ((h2.add h3).const_mul (h z))]
  apply integral_congr_ae
  filter_upwards [coord_ne_zero_ae θ,coord_translate_ne_zero_ae θ z] with ξ hξ hξ'
  have hsum:coord θ ξ+coord θ (z-ξ)=coord θ z:=by rw [coord_sub];ring
  have H:=R210.cotlar_multiplier_identity hξ hξ' (by rw [hsum];exact hz)
  rw [hsum] at H
  change h z*(h ξ+h (z-ξ))=h ξ*h (z-ξ)-1 at H
  linear_combination (s ξ*t (z-ξ))*H.symm

/-- Genuine polarized Cotlar identity on actual frequency functions, transported
through the true Fourier transform and actual physical multiplication. -/
theorem actual_cotlar_spectrum (θ:ℝ) (s t:Spectrum) :
    ((s.apply (hilbert θ)).product (t.apply (hilbert θ))).inverse =
      fun x=>s.inverse x*t.inverse x+ ((s.product (t.apply (hilbert θ))).apply (hilbert θ)).inverse x+
        (((s.apply (hilbert θ)).product t).apply (hilbert θ)).inverse x:=by
  funext x
  unfold Spectrum.inverse
  simp only [Real.fourierIntegralInv_eq']
  have H:=coord_ne_zero_ae θ
  let h:=hilbert θ
  let a:= (s.apply h).product (t.apply h)
  let b:=s.product t
  let c:=(s.product (t.apply h)).apply h
  let d:=((s.apply h).product t).apply h
  let E:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hE:Measurable E:=by unfold E;fun_prop
  have hEn:∀ ξ,‖E ξ‖≤1:=by intro ξ;unfold E;rw [Complex.norm_exp];simp
  have Hfreq:a.fn=ᵐ[volume] fun z=>b z+c z+d z:=by
    filter_upwards [H] with z hz
    have Q:=cotlar_frequency θ s t z hz
    change a z=b z+h z*(s.product (t.apply h) z+(s.apply h).product t z) at Q
    exact Q.trans (by change b z+h z*(_+_)=b z+h z*_+h z*_;rw [mul_add];ring)
  have hInt (e:Spectrum):Integrable (fun ξ=>E ξ*e ξ):=e.int.bdd_mul hE.aestronglyMeasurable ⟨1,hEn⟩
  have H1:(∫ v,E v*a v)=(∫ v,E v*b v)+(∫ v,E v*c v)+(∫ v,E v*d v):=by
    rw [←integral_add (hInt b) (hInt c),←integral_add (f:=fun ξ=>E ξ*b ξ+E ξ*c ξ) (g:=fun ξ=>E ξ*d ξ) ((hInt b).add (hInt c)) (hInt d)]
    apply integral_congr_ae
    filter_upwards [Hfreq] with ξ hx
    change a ξ=b ξ+c ξ+d ξ at hx
    rw [hx];ring
  have Hb:(∫ v,E v*b v)=(∫ v,E v*s v)*(∫ v,E v*t v):=by
    have H:=Spectrum.inverse_product s t x
    simpa [Spectrum.inverse,Real.fourierIntegralInv_eq',smul_eq_mul,E,b] using H
  rw [Hb] at H1
  simpa [E,a,b,c,d,h,smul_eq_mul] using H1

end
end R210.Actual
