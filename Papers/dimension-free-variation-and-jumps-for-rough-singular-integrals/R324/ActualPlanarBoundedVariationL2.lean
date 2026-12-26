import R324.ActualPlanarAllRadiiVariationL2
import R324.ActualPlanarBoundedJumpL2
import R324.ActualJumpAELimit
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_planar_unit_variation_bounded_budget_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {J q:ℝ}(hJ:0<J)(hq:2<q)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*ENNReal.ofReal (J^2):=by
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤M:=fun n x=>inputMollified_bound hmf hM n x
  have hAE:∀ᵐx:Plane∂volume,∀i:Time N,Tendsto
      (fun n=>euclideanPlaneAnnulus K (inputMollified f n) (r i) R x) atTop
      (𝓝 (euclideanPlaneAnnulus K f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>actual_inputMollified_annulus_ae_limit hmK hK hmf hM (hr0 i)
  apply actual_finite_variation_L2_ae_limit volume (fun n x i=>euclideanPlaneAnnulus K (inputMollified f n) (r i) R x)
    (fun x i=>euclideanPlaneAnnulus K f (r i) R x)
    (fun n i=>euclideanPlaneAnnulus_measurable hmK hK (hg n) (hBound n) (hr0 i)) (by linarith:0<q) hAE (planarUnitVariationBudget q*ENNReal.ofReal (J^2))
  intro n
  have hI:∫⁻x,ENNReal.ofReal (‖inputMollifiedSchwartz hmf hM n x‖^2)≤ENNReal.ofReal (J^2):=
    (actual_inputMollified_L2_contraction hmf n).trans hInput
  exact actual_planar_unit_variation_all_radii_class_L2 hmK hZero hMod r hr hr0 R hR (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ hq hI

/-- Actual uniform estimate with the exact input squared norm and no
auxiliary positive budget, for all bounded measurable planar data. -/
theorem actual_planar_unit_variation_bounded_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {q:ℝ}(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let F:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^2)
  have hP:=planarUnitVariationBudget_pos q
  by_cases hF:F=⊤
  · change _≤planarUnitVariationBudget q*F
    rw [hF,ENNReal.mul_top hP.ne']
    exact le_top
  let J:ℕ→ℝ:=fun n=>Real.sqrt (F.toReal+1/((n:ℝ)+1))
  have hJ:∀n,0<J n:=fun n=>Real.sqrt_pos.mpr (by positivity)
  have hEq:∀n,J n^2=F.toReal+1/((n:ℝ)+1):=fun n=>Real.sq_sqrt (by positivity)
  have hI:∀n,F≤ENNReal.ofReal (J n^2):=by
    intro n
    rw [hEq,←ENNReal.ofReal_toReal hF,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((n:ℝ)+1) by positivity))
  have hAll:∀n,(∫⁻x,(finiteVariationPower (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*ENNReal.ofReal (J n^2):=fun n=>
    actual_planar_unit_variation_bounded_budget_L2 hmK hZero hMod r hr hr0 R hR hmf hM (hJ n) hq (hI n)
  have hT:Tendsto (fun n=>planarUnitVariationBudget q*ENNReal.ofReal (J n^2)) atTop (𝓝 (planarUnitVariationBudget q*F)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun n:ℕ=>F.toReal+1/((n:ℝ)+1)) atTop (𝓝 F.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add F.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hF] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr (planarUnitVariationBudget_ne_top q))
  exact ge_of_tendsto hT (Eventually.of_forall hAll)
end
end R324
