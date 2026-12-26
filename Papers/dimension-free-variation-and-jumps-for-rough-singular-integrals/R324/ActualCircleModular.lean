import R324.ActualOrliczNorm
namespace R324
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section

lemma measurable_Phi_norm_div {X:Type*}[MeasurableSpace X]{g:X→ℂ}(hm:Measurable g)
    {a:ℝ}(ha:0<a):Measurable (fun x=>Phi (‖g x‖/a)):=by
  have H:=continuous_PhiAbs.measurable.comp (hm.norm.div_const a)
  have he:(fun x=>PhiAbs (‖g x‖/a))=fun x=>Phi (‖g x‖/a):=funext fun x=>PhiAbs_eq_Phi (div_nonneg (norm_nonneg _) ha.le)
  rw [←he]
  exact H

theorem circleKernel_actual_modular {Ω:Circle→ℂ}
    (hm:Measurable Ω)(hΩ:Integrable Ω circleProb)
    {a:ℝ}(ha:0<a)(hΦ:Integrable (fun z=>Phi (‖Ω z‖/a)) circleProb)
    (ν:Measure Circle)[IsProbabilityMeasure ν]:
    Integrable (fun z=>Phi (‖circleKernel ν Ω z‖/(2*a))) circleProb ∧
      (∫z,Phi (‖circleKernel ν Ω z‖/(2*a)) ∂circleProb)≤
        ∫z,Phi (‖Ω z‖/a) ∂circleProb:=by
  let φ:=fun z=>Phi (‖Ω z‖/a)
  have hmφ:Measurable φ:=measurable_Phi_norm_div hm ha
  have hShiftΩ:=circle_shift_product_integrable hm hΩ ν
  have hShiftφ:=circle_shift_product_integrable hmφ hΦ ν
  have hShiftφ' : Integrable (fun p:Circle×Circle=>φ (p.1*p.2⁻¹)) (circleProb.prod ν):=hShiftφ
  have hPt:∀ᵐz∂circleProb,Phi (‖circleKernel ν Ω z‖/(2*a))≤
      (φ z+∫w,φ (z*w⁻¹) ∂ν)/2:=by
    filter_upwards [hShiftΩ.prod_right_ae,hShiftφ.prod_right_ae] with z hzΩ hzφ
    have hTri:‖circleKernel ν Ω z‖≤‖Ω z‖+∫w,‖Ω (z*w⁻¹)‖ ∂ν:=
      (norm_sub_le _ _).trans (add_le_add_left (norm_integral_le_integral_norm _) _)
    have hD:‖circleKernel ν Ω z‖/(2*a)≤(‖Ω z‖/a+∫w,‖Ω (z*w⁻¹)‖/a ∂ν)/2:=by
      calc
        _≤(‖Ω z‖+∫w,‖Ω (z*w⁻¹)‖ ∂ν)/(2*a):=div_le_div_of_nonneg_right hTri (by positivity)
        _=_:=by
          rw [integral_div]
          ring
    have hN:0≤∫w,‖Ω (z*w⁻¹)‖/a ∂ν:=integral_nonneg fun _=>div_nonneg (norm_nonneg _) ha.le
    have hMo:=Phi_le_Phi (div_nonneg (norm_nonneg _) (by positivity)) hD
    have hMi:=Phi_add_div_two_le (div_nonneg (norm_nonneg (Ω z)) ha.le) hN
    have hj:=Phi_integral_le_integral_Phi (fun w=>div_nonneg (norm_nonneg (Ω (z*w⁻¹))) ha.le)
      (hzΩ.norm.div_const a) hzφ
    unfold φ at *
    linarith
  have hR:Integrable (fun z=>(φ z+(∫w,φ (z*w⁻¹) ∂ν))/2) circleProb:=
    (hΦ.add hShiftφ'.integral_prod_left).div_const 2
  have hL:Integrable (fun z=>Phi (‖circleKernel ν Ω z‖/(2*a))) circleProb:=
    hR.mono' (measurable_Phi_norm_div (circleKernel_measurable hm ν) (by positivity)).aestronglyMeasurable
      (by filter_upwards [hPt] with z hz
          rw [Real.norm_of_nonneg (Phi_nonneg (div_nonneg (norm_nonneg _) (by positivity)))]
          exact hz)
  refine ⟨hL,(integral_mono_ae hL hR hPt).trans_eq ?_⟩
  rw [integral_div,integral_add hΦ hShiftφ'.integral_prod_left,integral_integral_swap hShiftφ']
  have he(w:Circle):(∫z,φ (z*w⁻¹) ∂circleProb)=∫z,φ z ∂circleProb:=
    integral_mul_right_eq_self φ w⁻¹
  simp_rw [he,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
  unfold φ
  ring

end
end R324
