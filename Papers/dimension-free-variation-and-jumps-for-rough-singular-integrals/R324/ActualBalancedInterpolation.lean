import R324.ActualSublinearInterpolation
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
lemma balanced_scale_power (d:ℝ≥0∞)(hd:d≠0)(hdt:d≠⊤)(u v w:ℝ)(hw:0<w):
    ENNReal.ofReal ((d.toReal^u)^v/w)=d^(u*v)*ENNReal.ofReal w⁻¹:=by
  have hh:0<d.toReal:=ENNReal.toReal_pos hd hdt
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hh.le _) _),←Real.rpow_mul hh.le]
  rw [←ENNReal.ofReal_rpow_of_pos hh,ENNReal.ofReal_toReal hdt]
/-- The two optimized branches of actual sublinear interpolation.
The decay parameter is genuine finite and positive and may depend on the offset. -/
theorem actual_balanced_sublinear {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
    (T:(X→ℂ)→X→ℝ)
    (hm:∀f,BoundedData μ f→Measurable (T f))(hpos:∀f,BoundedData μ f→∀x,0≤T f x)
    (hSub:∀f g,BoundedData μ f→BoundedData μ g→∀x,T (f+g) x≤2*(T f x+T g x))
    {r p s:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)
    (Cr Cs d:ℝ≥0∞)(hd:d≠0)(hdt:d≠⊤)(lo:Bool)
    (hR:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^r) ∂μ)≤
      (Cr*(if lo then d else 1))*(∫⁻x,ENNReal.ofReal (‖f x‖^r) ∂μ))
    (hS:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^s) ∂μ)≤
      (Cs*(if lo then 1 else d))*(∫⁻x,ENNReal.ofReal (‖f x‖^s) ∂μ))
    {f:X→ℂ}(hf:BoundedData μ f):
    (∫⁻x,ENNReal.ofReal ((T f x)^p) ∂μ)≤
      (ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹+
       ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*
        d^(if lo then (s-p)/(s-r) else (p-r)/(s-r))*(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ):=by
  let u:ℝ:=if lo then 1/(s-r) else -1/(s-r)
  let a:=d.toReal^u
  have ha:0<a:=Real.rpow_pos_of_pos (ENNReal.toReal_pos hd hdt) _
  have h:=actual_sublinear_interpolation T hm hpos hSub hr hrp hps hp ha _ _ hR hS hf
  refine h.trans_eq ?_
  rw [show ENNReal.ofReal (a^(r-p)/(p-r))=d^(u*(r-p))*ENNReal.ofReal (p-r)⁻¹ from
    balanced_scale_power d hd hdt u (r-p) (p-r) (by linarith),
    show ENNReal.ofReal (a^(s-p)/(s-p))=d^(u*(s-p))*ENNReal.ofReal (s-p)⁻¹ from
    balanced_scale_power d hd hdt u (s-p) (s-p) (by linarith)]
  have hsr:s-r≠0:=by linarith
  cases lo
  · simp only [Bool.false_eq_true,if_false,mul_one]
    have hu:u= -1/(s-r):=rfl
    have e1:u*(r-p)=(p-r)/(s-r):=by rw [hu];ring
    have e2:1+u*(s-p)=(p-r)/(s-r):=by rw [hu];field_simp <;> ring
    rw [e1]
    have hD:d*d^(u*(s-p))=d^((p-r)/(s-r)):=by
      conv_lhs=> lhs; rw [←ENNReal.rpow_one d]
      rw [←ENNReal.rpow_add _ _ hd hdt,e2]
    congr 1
    calc
      _=((ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹)*d^((p-r)/(s-r))+
          (ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*(d*d^(u*(s-p)))):=by ring
      _=_:=by rw [hD];ring
  · simp only [if_pos rfl,if_true,mul_one]
    have hu:u=1/(s-r):=rfl
    have e1:1+u*(r-p)=(s-p)/(s-r):=by rw [hu];field_simp <;> ring
    have e2:u*(s-p)=(s-p)/(s-r):=by rw [hu];ring
    -- combine the one additional decay factor with the first endpoint
    rw [e2]
    have hD:d*d^(u*(r-p))=d^((s-p)/(s-r)):=by
      conv_lhs=> lhs; rw [←ENNReal.rpow_one d]
      rw [←ENNReal.rpow_add _ _ hd hdt,e1]
    congr 1
    calc
      _=((ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹)*(d*d^(u*(r-p)))+
          (ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*d^((s-p)/(s-r))):=by ring
      _=_:=by rw [hD];ring
end
end R324
