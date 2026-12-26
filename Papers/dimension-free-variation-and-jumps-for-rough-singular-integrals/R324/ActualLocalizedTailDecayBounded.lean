import R324.ActualDoubleLongRawMVJ
import R324.ActualLocalizedTailMaxL2
import R324.ActualLocalizedTailVariationL2
import R324.ActualJumpAELimit
import R324.ActualL2SourceNorm
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
noncomputable section
set_option maxHeartbeats 3500000
lemma localizedTailOperator_measurable_actual {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f:Plane→ℂ}(hmf:Measurable f):
    Measurable (localizedTailOperator K S h l f):=
  Finset.measurable_sum _ (fun j _=>actualAnnulusAt_measurable hmK hK _ (heatDifference_measurable_actual _ hmf))
lemma localizedTail_actual_ae_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f){M:ℝ}(hM:∀n x,‖g n x‖≤M)
    (hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>localizedTailOperator K S h l (g n) x) atTop
      (𝓝 (localizedTailOperator K S h l f x)):=by
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>localizedAnnulusOperator K j h (g n) x) atTop
     (𝓝 (localizedAnnulusOperator K j h f x)):=by
    intro j
    exact actual_shiftConvolution_ae_limit annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) (fun n=>heatDifference (j-h) (g n)) (heatDifference (j-h) f)
      (fun n=>heatDifference_measurable_actual _ (hmg n)) (heatDifference_measurable_actual _ hmf)
      (fun n=>heatDifference_bound_actual _ (hmg n) (hM n)) (actual_heatDifference_ae_limit _ g f hmg hmf hM hLim)
  filter_upwards [ae_all_iff.mpr hEach] with x hx
  unfold localizedTailOperator
  exact tendsto_finset_sum _ (fun j _=>hx j)
def originalLongDecayC (m:ℕ)(h:ℤ)(q:ℝ):ℝ≥0∞:=
  ENNReal.ofReal ((6000*variationScale q)^2)*(offsetFactor m h)^2
lemma originalLongDecayC_finite (m:ℕ)(h:ℤ)(q:ℝ):originalLongDecayC m h q≠⊤:=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (offsetFactor_finite _ _))

theorem actual_originalLocalized_L2_bounded_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (S:Finset ℤ)(h:ℤ){N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q lam:ℝ}(hq:2<q)(hlam:0<lam)
    {f:Plane→ℂ}(hmf:Measurable f){M J:ℝ}(hM:∀x,‖f x‖≤M)(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i=>localizedTailOperator K S h (l i) f x))≤originalLongDecayC m h q*ENNReal.ofReal (J^2) ∧
    (∫⁻x,(finiteVariationPower (fun i=>localizedTailOperator K S h (l i) f x) q)^(2/q))≤originalLongDecayC m h q*ENNReal.ofReal (J^2) ∧
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤originalLongDecayC m h q*ENNReal.ofReal (J^2):=by
  let g:=inputMollified f
  have hmg:∀n,Measurable (g n):=fun n=>(inputMollifiedSchwartz hmf hM n).continuous.measurable
  have hBg:∀n x,‖g n x‖≤M:=fun n=>inputMollified_bound hmf hM n
  have hBudgetG:∀n,(∫⁻x,ENNReal.ofReal (‖g n x‖^2))≤ENNReal.ofReal (J^2):=fun n=>(actual_inputMollified_L2_contraction hmf n).trans hBudget
  let a:=fun n x i=>localizedTailOperator K S h (l i) (g n) x
  let b:=fun x i=>localizedTailOperator K S h (l i) f x
  have hma:∀n i,Measurable (fun x=>a n x i):=fun n i=>localizedTailOperator_measurable_actual hmK hK S h (l i) (hmg n)
  have hAE:∀ᵐx:Plane ∂volume,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)):=
    ae_all_iff.mpr (fun i=>localizedTail_actual_ae_limit hmK hK S h (l i) g f hmg hmf hBg (actual_inputMollified_ae_tendsto hmf hM))
  have hA1:annularL1 K≤ENNReal.ofReal 1:=by simpa using hLA
  have hA2:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal 1:=by simpa using hAtom
  have hEq:ENNReal.ofReal ((variationScale q*6000*offsetCost m 1 h*J)^2)=originalLongDecayC m h q*ENNReal.ofReal (J^2):=by
    have hP:0≤offsetCost m 1 h:=(offsetCost_pos m (by norm_num:0<(1:ℝ)) h).le
    have hC:0≤variationScale q:= (variationScale_pos q).le
    unfold originalLongDecayC
    rw [show variationScale q*6000*offsetCost m 1 h*J=(6000*variationScale q)*(offsetCost m 1 h)*J by ring,
      mul_pow,mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hP,offsetCost_ofReal m (by norm_num:0≤(1:ℝ)) h,
      ENNReal.ofReal_one,one_mul]
  have hSm:ENNReal.ofReal ((6000*offsetCost m 1 h*J)^2)≤originalLongDecayC m h q*ENNReal.ofReal (J^2):=by
    rw [←hEq]
    apply ENNReal.ofReal_le_ofReal
    have hC:1≤variationScale q:=by unfold variationScale;exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    have hD:0≤6000*offsetCost m 1 h*J:=mul_nonneg (mul_nonneg (by norm_num) (offsetCost_pos m (by norm_num:0<(1:ℝ)) h).le) hJ.le
    exact pow_le_pow_left₀ hD (by calc
      _≤variationScale q*(6000*offsetCost m 1 h*J):=le_mul_of_one_le_left hD hC
      _=_:=by ring) 2
  refine ⟨actual_finite_max_L2_ae_limit volume a b hma hAE _ (fun n=>?_),?_,?_⟩
  · exact (actual_localized_tail_max_L2 hmK hK hZero m (by norm_num) hA1 hA2 S h l hl
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ (hBudgetG n)).trans hSm
  · refine actual_finite_variation_L2_ae_limit volume a b hma (by linarith:0<q) hAE _ (fun n=>?_)
    exact (actual_localized_tail_variation_L2 hmK hK hZero m (by norm_num) hA1 hA2 S h l hl hq
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ (hBudgetG n)).trans_eq hEq
  · apply actual_jump_L2_ae_limit volume a b hma hAE hlam
    intro n
    exact (actual_localized_tail_jump_L2 hmK hK hZero m (by norm_num) hA1 hA2 S h l hl
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ hlam (hBudgetG n)).trans hSm

theorem actual_originalLocalized_L2_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (S:Finset ℤ)(h:ℤ){N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q lam:ℝ}(hq:2<q)(hlam:0<lam)
    {f:Plane→ℂ}(hf:BoundedData volume f):
    (∫⁻x,finiteMaxSq (fun i=>localizedTailOperator K S h (l i) f x))≤originalLongDecayC m h q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)) ∧
    (∫⁻x,(finiteVariationPower (fun i=>localizedTailOperator K S h (l i) f x) q)^(2/q))≤originalLongDecayC m h q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)) ∧
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤originalLongDecayC m h q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hF: (∫⁻x,ENNReal.ofReal (‖f x‖^2))≠⊤:=by
    simpa [Real.rpow_two] using boundedData_power_finite hf (p:=2) (by norm_num)
  have hC:=originalLongDecayC_finite m h q
  have h:=fun J hJ hBudget=>actual_originalLocalized_L2_bounded_budget hmK hK hZero m hLA hAtom S h l hl hq hlam hf.1 hf.2.2.choose_spec.2 (J:=J) hJ hBudget
  exact ⟨squared_bound_of_all_positive_budgets hF hC (fun J hJ hBJ=>(h J hJ hBJ).1),
    squared_bound_of_all_positive_budgets hF hC (fun J hJ hBJ=>(h J hJ hBJ).2.1),
    squared_bound_of_all_positive_budgets hF hC (fun J hJ hBJ=>(h J hJ hBJ).2.2)⟩
end
end R324
