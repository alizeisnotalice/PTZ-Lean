import R17.WeakGradientLocality
import R17.ActualBallSingularSobolev
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}[Nonempty (Fin d)]

def signedAbsGradient (u:X d→ℝ)(F:X d→X d)(x:X d):X d:=
  if 0≤u x then F x else -F x

lemma signedAbsGradient_measurable {u:X d→ℝ}{F:X d→X d}(hu:Measurable u)(hF:Measurable F):
    Measurable (signedAbsGradient u F):=hF.ite (measurableSet_le measurable_const hu) hF.neg

lemma signedAbsGradient_norm (u:X d→ℝ)(F:X d→X d)(x:X d):
    ‖signedAbsGradient u F x‖=‖F x‖:=by unfold signedAbsGradient;split_ifs <;> simp

lemma WeakGradient.congr_ae_field {u:X d→ℝ}{F H:X d→X d}(hF:WeakGradient u F)
    (hFH:F=ᵐ[(volume:Measure (X d))]H):WeakGradient u H:=by
  refine ⟨hF.1.congr hFH,?_⟩
  intro φ hφ hK v
  rw [hF.2 φ hφ hK v]
  apply integral_congr_ae
  filter_upwards [hFH] with x hx
  rw [hx]

lemma WeakGradient.neg {u:X d→ℝ}{F:X d→X d}(hF:WeakGradient u F):
    WeakGradient (fun x=> -u x) (fun x=> -F x):=by
  refine ⟨hF.1.neg,?_⟩
  intro φ hφ hK v
  simp_rw [neg_mul,inner_neg_left,mul_neg,integral_neg,neg_neg]
  linarith [hF.2 φ hφ hK v]

/-- Absolute-value chain rule by true BV absolute continuity and actual
distributional locality on the positive and negative sets. -/
theorem actual_weakGradient_abs {u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hm:Measurable u)(hF:WeakGradient u F)(hmF:Measurable F):
    WeakGradient (fun x=>|u x|) (signedAbsGradient u F):=by
  let G:=densityPolar volume F hmF hF.1 hF.2
  obtain ⟨K,hK⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  have hKAC:K.mass≪volume:=hK.trans (withDensity_absolutelyContinuous _ _)
  obtain ⟨_,V,hVi,_,hIBP⟩:=actualW11_of_ac_polar hu.abs.locallyIntegrable K hKAC
  let W:=hVi.1.mk V
  have hWV:V=ᵐ[(volume:Measure (X d))]W:=hVi.1.ae_eq_mk
  have hW:WeakGradient (fun x=>|u x|) W:=(show WeakGradient (fun x=>|u x|) V from ⟨hVi,hIBP⟩).congr_ae_field hWV
  have hmW:Measurable W:=hVi.1.stronglyMeasurable_mk.measurable
  let P:Set (X d):={x|0≤u x}
  let N:Set (X d):={x|u x<0}
  have hP:MeasurableSet P:=measurableSet_le measurable_const hm
  have hN:MeasurableSet N:=measurableSet_lt hm measurable_const
  have hWP:=weakGradient_eq_on_contact hu.abs.locallyIntegrable hu.locallyIntegrable hW hF hmW hmF hP
    (ae_restrict_of_forall_mem hP fun x hx=>abs_of_nonneg hx)
  have hWN:=weakGradient_eq_on_contact hu.abs.locallyIntegrable hu.neg.locallyIntegrable hW hF.neg hmW hmF.neg hN
    (ae_restrict_of_forall_mem hN fun x hx=>abs_of_neg hx)
  apply hW.congr_ae_field
  filter_upwards [(ae_restrict_iff' hP).mp hWP,(ae_restrict_iff' hN).mp hWN] with x hp hn
  unfold signedAbsGradient
  split_ifs with hx
  · exact hp hx
  · exact hn (lt_of_not_ge hx)

lemma weakGradient_zero_on_value_zero {u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hm:Measurable u)(hF:WeakGradient u F)(hmF:Measurable F):
    ∀ᵐ x∂(volume:Measure (X d)),u x=0→F x=0:=by
  let Z:Set (X d):={x|u x=0}
  have hZ:MeasurableSet Z:=measurableSet_eq_fun hm measurable_const
  have h0:WeakGradient (fun _:X d=>(0:ℝ)) (fun _:X d=>(0:X d)):=⟨integrable_zero _ _ _,by intro φ hφ hK v;simp⟩
  exact (ae_restrict_iff' hZ).mp (weakGradient_eq_on_contact hu.locallyIntegrable (locallyIntegrable_const 0)
    hF h0 hmF measurable_const hZ (ae_restrict_of_forall_mem hZ fun _ hx=>hx))

end
end R17
