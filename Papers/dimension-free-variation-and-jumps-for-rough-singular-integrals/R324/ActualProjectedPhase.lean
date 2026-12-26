import R324.ActualCirclePairDensity
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate Interval
noncomputable section
set_option maxHeartbeats 3200000

def projectedPhaseAverage (K:Circle→ℂ)(s:ℝ)(w:ℂ)(t:ℝ):ℂ:=
  ∫z,K z*oscPhase (s*((z:ℂ)*w).re) t ∂circleProb

lemma oscPhase_mul_conj (a b t:ℝ):oscPhase a t*conj (oscPhase b t)=oscPhase (a-b) t:=by
  unfold oscPhase
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp
  push_cast
  ring

lemma projectedPhaseAverage_integrable {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ)(t:ℝ):
    Integrable (fun z=>K z*oscPhase (s*((z:ℂ)*w).re) t) circleProb:=by
  have hm:Measurable (fun z:Circle=>oscPhase (s*((z:ℂ)*w).re) t):=
    (show Continuous (fun a:ℝ=>oscPhase a t) by unfold oscPhase;fun_prop).measurable.comp
      (measurable_const.mul (angularProjection_measurable w))
  simpa only [mul_comm] using hK.bdd_mul hm.aestronglyMeasurable ⟨1,fun z=>le_of_eq (oscPhase_norm _ _)⟩

lemma oscPhase_joint_continuous:Continuous (fun p:ℝ×ℝ=>oscPhase p.1 p.2):=by
  unfold oscPhase
  exact continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)

lemma projectedPhaseAverage_continuous {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    Continuous (projectedPhaseAverage K s w):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold projectedPhaseAverage
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hK.norm
  · exact Eventually.of_forall (fun z=>(continuous_const.mul (oscPhase_continuous (s*((z:ℂ)*w).re))).continuousAt)
  · exact Eventually.of_forall (fun u=>(projectedPhaseAverage_integrable hK s w u).aestronglyMeasurable)
  · exact Eventually.of_forall (fun u=>Eventually.of_forall fun z=>by rw [norm_mul,oscPhase_norm,mul_one])

lemma projectedPhaseAverage_measurable {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    Measurable (projectedPhaseAverage K s w):=(projectedPhaseAverage_continuous hK s w).measurable

lemma projectedPhaseAverage_bound {K:Circle→ℂ}(s:ℝ)(w:ℂ)(t:ℝ):
    ‖projectedPhaseAverage K s w t‖≤∫z,‖K z‖ ∂circleProb:=by
  unfold projectedPhaseAverage
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun z=>by
    change ‖K z*oscPhase (s*((z:ℂ)*w).re) t‖=‖K z‖
    rw [norm_mul,oscPhase_norm,mul_one]))

lemma projectedPhaseAverage_cancel {K:Circle→ℂ}(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(s t:ℝ)(w:ℂ)(hw:‖w‖=1):
    ‖projectedPhaseAverage K s w t‖≤abs s*abs t*(∫z,‖K z‖ ∂circleProb):=by
  have hI:=projectedPhaseAverage_integrable hK s w t
  have he:projectedPhaseAverage K s w t=∫z,K z*(oscPhase (s*((z:ℂ)*w).re) t-1) ∂circleProb:=by
    simp_rw [mul_sub,mul_one]
    rw [integral_sub hI hK,hZero,sub_zero]
    rfl
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono ((hI.sub hK).norm.congr (Eventually.of_forall fun z=>by simp [mul_sub]))
    (hK.norm.const_mul _)
  intro z
  change ‖K z*(oscPhase (s*((z:ℂ)*w).re) t-1)‖≤abs s*abs t*‖K z‖
  rw [norm_mul,mul_comm (abs s*abs t)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (oscPhase_sub_one_le _ t).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (angularProjection_abs_le_one w hw z)) (abs_nonneg _)

lemma projectedPhaseAverage_square (K:Circle→ℂ)(hmK:Measurable K)(hK:Integrable K circleProb)
    (s:ℝ)(w:ℂ)(t:ℝ):
    projectedPhaseAverage K s w t*conj (projectedPhaseAverage K s w t)=
      ∫p:Circle×Circle,K p.1*conj (K p.2)*oscPhase (s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re)) t ∂circleProb.prod circleProb:=by
  let f:Circle→ℂ:=fun z=>K z*oscPhase (s*((z:ℂ)*w).re) t
  have hf:Integrable f circleProb:=projectedPhaseAverage_integrable hK s w t
  have hcf:Integrable (fun z=>conj (f z)) circleProb:=Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  change (∫z,f z ∂circleProb)*conj (∫z,f z ∂circleProb)=_
  rw [←integral_conj]
  have hs:(∫z,f z ∂circleProb)*(∫z,conj (f z) ∂circleProb)=
      ∫p:Circle×Circle,f p.1*conj (f p.2) ∂circleProb.prod circleProb:=by
    rw [integral_prod _ (hf.mul_prod hcf)]
    simp_rw [integral_const_mul,integral_mul_const]
  rw [hs]
  apply integral_congr_ae (Eventually.of_forall _)
  intro p
  unfold f
  rw [map_mul]
  have hEq:oscPhase (s*((p.1:ℂ)*w).re) t*conj (oscPhase (s*((p.2:ℂ)*w).re) t)=
      oscPhase (s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re)) t:=by rw [oscPhase_mul_conj,mul_sub]
  calc
    _=K p.1*conj (K p.2)*(oscPhase (s*((p.1:ℂ)*w).re) t*conj (oscPhase (s*((p.2:ℂ)*w).re) t)):=by ring
    _=_:=by rw [hEq]

end
end R324
