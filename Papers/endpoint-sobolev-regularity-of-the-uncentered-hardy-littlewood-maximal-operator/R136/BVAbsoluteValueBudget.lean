import R136.BVAbsoluteValue
import R136.BVGradientFromSup
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

/-- Genuine absolute-value BV certificate with a dimension-dependent
total variation bound (sufficient for aperture constants); no assumed
BV chain rule. -/
theorem actualBV_absolute_polar_budget {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume)(G:PolarGradient univ u):
    ∃ H:PolarGradient univ (fun x=>|u x|),H.mass univ≤ENNReal.ofReal (6*(d:ℝ))*G.mass univ:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hAbs:LocallyIntegrable (fun x=>|u x|) volume:=by
    simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp (hu.locallyIntegrableOn univ).norm
  let C:ℝ:=2*(G.mass univ).toReal
  obtain ⟨H,hH⟩:=actualGradient_of_sup_actions _ hAbs (fun _=>C) (fun _=>by unfold C;positivity) (by
    intro i φ B hB hb
    let v:=EuclideanSpace.single i (1:ℝ)
    have hv:‖v‖=1:=by simp [v]
    change ‖-(∫ x,|u x| *fderiv ℝ φ.1 x v)‖≤C*B
    rw [norm_neg,Real.norm_eq_abs]
    have H:=absolute_weighted_action hu G φ.1 φ.2.1 φ.2.2 v
    rw [hv,mul_one] at H
    have hI:(∫ x,|φ.1 x| ∂G.mass)≤B*(G.mass univ).toReal:=by
      have HH:=integral_mono_of_nonneg (μ:=G.mass) (Eventually.of_forall fun x=>abs_nonneg (φ.1 x))
        (integrable_const B) (Eventually.of_forall hb)
      simpa only [integral_const,smul_eq_mul,Measure.real_def,mul_comm B] using HH
    exact H.trans (by unfold C; linarith))
  refine ⟨H,hH.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  unfold C
  rw [show (d:ℝ)*(3*(2*(G.mass univ).toReal))=6*(d:ℝ)*(G.mass univ).toReal by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal G.finite.ne]

end
end R136
