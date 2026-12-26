import R324.ActualCircularEnergyParseval
import R324.ActualCircularEnergyBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000
lemma frequencyCircularEnergy_eq (K:Circle→ℂ)(hmK:Measurable K)(R:ℝ)(ξ:Plane):
    frequencyCircularEnergy K R ξ=ENNReal.ofReal (circularEnergySymbol K R ξ):=by
  unfold frequencyCircularEnergy circularEnergySymbol
  apply radialSquare_eq_ofReal
  · have hP:Measurable (fun t:ℝ=>(R*t,ξ)):=(measurable_const.mul measurable_id).prodMk measurable_const
    let b:ℝ×Plane→ℂ:=fun p=>circularSymbol K p.1 p.2
    let c:ℝ→ℝ×Plane:=fun t=>(R*t,ξ)
    have hc:Measurable c:=hP
    have hb:Measurable b:=circularSymbol_joint_measurable (K:=K) hmK
    have hh:Measurable (b∘c):=hb.comp hc
    simpa only [b,c,Function.comp_def] using hh
  · intro t
    exact shiftMultiplier_bound circleProb ξ
lemma actual_schwartz_fourier_lintegral (f:SchwartzMap Plane ℂ):
    (∫⁻ξ,ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2))=∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
  have hi:Integrable (fun w=>‖𝓕 (f:Plane→ℂ) w‖):=(schwartz_fourier_integrable f).norm
  have hFi:Integrable (fun w=>‖𝓕 (f:Plane→ℂ) w‖^2):=by
    simpa only [pow_two] using hi.bdd_mul hi.aestronglyMeasurable
      ⟨_,fun w=>by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hB:∀x,‖f x‖≤M:=fun x=>by simpa using hM x
  have hf:Integrable (fun x=>‖f x‖^2):=by
    simpa only [pow_two] using f.integrable.norm.bdd_mul f.integrable.norm.aestronglyMeasurable
      ⟨M,fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hB x⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall fun _=>sq_nonneg _),
      ←ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _=>sq_nonneg _),actual_schwartz_parseval f]

/-- Integrate the exact short-scale derivative-square Fourier bound. -/
theorem actual_circular_spatial_energy_receiver {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ)(B:ℝ≥0∞)
    (hB:∀ξ:Plane,∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤B):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤B*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let E:ℤ→Plane→ℝ≥0∞:=fun j=>spatialCircularEnergy K ((2:ℝ)^j) f
  let W:ℤ→Plane→ℝ≥0∞:=fun j=>frequencyCircularEnergy K ((2:ℝ)^j)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hE:∀j,Measurable (E j):=fun j=>spatialCircularEnergy_measurable hmK f.continuous.measurable _
  have hW:∀j,Measurable (W j):=fun j=>frequencyCircularEnergy_measurable hmK _
  have hF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner f.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x,∑j∈S,E j x)≤_
  rw [lintegral_finset_sum S (fun j _=>hE j)]
  have hEq:∀j,(∫⁻x,E j x)=∫⁻ξ,W j ξ*F ξ:=fun j=>actual_circular_energy_parseval hmK hK f _
  simp_rw [hEq]
  rw [←lintegral_finset_sum S (fun j _=>(hW j).mul hF)]
  have hh:(∫⁻ξ,∑j∈S,W j ξ*F ξ)≤∫⁻ξ,B*F ξ:=by
    apply lintegral_mono
    intro ξ
    change (∑j∈S,W j ξ*F ξ)≤B*F ξ
    rw [←Finset.sum_mul]
    apply mul_le_mul_right'
    unfold W
    simp_rw [frequencyCircularEnergy_eq K hmK]
    exact hB ξ
  exact hh.trans_eq (by rw [lintegral_const_mul _ hF];unfold F;rw [actual_schwartz_fourier_lintegral f])
theorem actual_circular_spatial_energy_log_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(f:SchwartzMap Plane ℂ)(m:ℕ)(A:ℝ≥0∞)
    (hLA:circularEnergyL1 K≤A)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤
      (2*A+((8*m:ℕ):ℝ≥0∞)*A+A*(1-circularEnergyRatio)⁻¹)*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  exact actual_circular_spatial_energy_receiver hmK hK S f _ (fun ξ=>actual_circular_energy_log_budget hmK hK hZero S ξ m A hLA hAtom)
end
end R324
