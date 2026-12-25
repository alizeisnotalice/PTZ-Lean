import R17.ActualJointContinuity
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}[Nonempty (Fin d)]
theorem actual_W11_max_value_finite (hd:2≤d){u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hF:WeakGradient u F){α:ℝ}(hα:0≤α):
    qMoment (bvSobolevExponent d) (actualMaxReal α (fun y=>|u y|))<⊤:=by
  let v:=hu.1.mk u
  have he:u=ᵐ[(volume:Measure (X d))]v:=hu.1.ae_eq_mk
  have hv:Integrable v volume:=hu.congr he
  have hm:Measurable v:=hu.1.stronglyMeasurable_mk.measurable
  obtain ⟨G,_,_⟩:=actual_W11_input_polar F hF.1 hF.2
  let G':=polarGradient_ae_congr G he
  obtain ⟨D,_⟩:=actualBV_absolute_polar_budget hv.locallyIntegrable G'
  let p:=bvSobolevExponent d
  have hp:1<p:=bvSobolevExponent_gt_one hd
  have hQ:qMoment p (fun y=>|v y|)<⊤:=(actual_BV_sobolev_moment_exact hd hv.abs (fun _=>abs_nonneg _) D).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (bvSobolevConstant_finite d)) (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le D.finite.ne))
  have hEq:actualMaxReal α (fun y=>|u y|)=actualMaxReal α (fun y=>|v y|):=by
    unfold actualMaxReal
    funext x
    exact congrArg ENNReal.toReal (congrFun (posMax_ae_congr_all (he.fun_comp fun z=>ENNReal.ofReal |z|) α) x)
  rw [hEq]
  have hB:=actual_maximal_strong_rpow hm.abs hv.abs (fun _=>abs_nonneg _) hα hp
  have hQ': (∫⁻x,ENNReal.ofReal (|v x|^p))<⊤:=by
    simpa only [qMoment,abs_abs] using hQ
  change qMoment p (actualMaxReal α (fun y=>|v y|))<⊤
  unfold qMoment
  have h0(x:X d):0≤actualMaxReal α (fun y=>|v y|) x:=ENNReal.toReal_nonneg
  simp_rw [abs_of_nonneg (h0 _)]
  exact hB.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ')

theorem actual_W11_max_difference_finite (hd:2≤d){u v:X d→ℝ}{F H:X d→X d}
    (hu:Integrable u volume)(hv:Integrable v volume)(hF:WeakGradient u F)(hH:WeakGradient v H)
    {α β:ℝ}(hα:0≤α)(hβ:0≤β):
    qMoment (bvSobolevExponent d) (fun x=>actualMaxReal α (fun y=>|u y|) x-
      actualMaxReal β (fun y=>|v y|) x)<⊤:=by
  let p:=bvSobolevExponent d
  have hp:0<p:=zero_lt_one.trans (bvSobolevExponent_gt_one hd)
  have hU:=actual_W11_max_value_finite hd hu hF hα
  have hV:=actual_W11_max_value_finite hd hv hH hβ
  have hM:=qMoment_triangle hp (actualMaxReal_measurable hα (fun y=>|u y|)) (g:=fun x=>-actualMaxReal β (fun y=>|v y|) x)
  have hN:qMoment p (fun x=>-actualMaxReal β (fun y=>|v y|) x)=qMoment p (actualMaxReal β (fun y=>|v y|)):=by
    unfold qMoment;simp only [abs_neg]
  rw [hN] at hM
  exact hM.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
    (ENNReal.add_lt_top.mpr ⟨hU,hV⟩))
end
end R17
