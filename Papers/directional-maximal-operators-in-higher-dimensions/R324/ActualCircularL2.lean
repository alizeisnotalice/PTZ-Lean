import R324.ActualCircularShift
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_circular_L2_lintegral {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (f:SchwartzMap Plane ℂ)(r:ℝ):
    (∫⁻x,ENNReal.ofReal (‖circularConvolution K r f x‖^2))=
      ∫⁻ξ,ENNReal.ofReal (‖circularSymbol K r ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hBound:∀x,‖f x‖≤M:=fun x=>by simpa using hM x
  have hC:=circularShift_measurable r
  have hI:Integrable (fun x=>‖circularConvolution K r f x‖^2):=
    shiftConvolution_square_integrable circleProb hmK hK hC f.integrable f.continuous hBound
  have hE:=actual_shiftConvolution_L2 circleProb hmK hK hC f.integrable f.continuous
    (schwartz_fourier_integrable f) ⟨M,hBound⟩
  have hFi:Integrable (fun w=>‖𝓕 (f:Plane→ℂ) w‖):=(schwartz_fourier_integrable f).norm
  have hF2:Integrable (fun w=>‖𝓕 (f:Plane→ℂ) w‖^2):=by
    simpa only [pow_two] using hFi.bdd_mul hFi.aestronglyMeasurable
      ⟨_,fun w=>by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  have hJ:Integrable (fun ξ=>‖circularSymbol K r ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
    refine hF2.bdd_mul (((shiftMultiplier_measurable circleProb hmK hC).norm.pow_const 2).aestronglyMeasurable)
      ⟨(∫z,‖K z‖ ∂circleProb)^2,fun ξ=>?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (shiftMultiplier_bound circleProb ξ) 2
  have hEq:(∫⁻x,ENNReal.ofReal (‖circularConvolution K r f x‖^2))=
      ∫⁻ξ,ENNReal.ofReal (‖circularSymbol K r ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>sq_nonneg _),
      ←ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall fun _=>by positivity)]
    exact congrArg ENNReal.ofReal hE
  exact hEq
end
end R324
