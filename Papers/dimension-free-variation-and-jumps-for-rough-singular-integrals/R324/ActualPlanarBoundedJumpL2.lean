import R324.ActualAnnulusAELimit
import R324.ActualJumpAELimit
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma euclideanPlaneAnnulus_measurable {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){u v:ℝ}(hu:0<u):
    Measurable (fun x=>euclideanPlaneAnnulus K f u v x):=by
  simp_rw [actual_physicalAnnulus_eq_shift hmK hK hmf hM hu]
  unfold shiftConvolution
  have h:Measurable (fun p:Plane×(Circle×ℝ)=>annulusWeight K p.2*f (p.1-physicalAnnulusShift p.2)):=
    ((annulusWeight_measurable hmK).comp measurable_snd).mul
      (hmf.comp (measurable_fst.sub (physicalAnnulusShift_measurable.comp measurable_snd)))
  haveI:SigmaFinite (physicalAnnulusMeasure u v):=by unfold physicalAnnulusMeasure;infer_instance
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=physicalAnnulusMeasure u v)).measurable

theorem actual_planar_unit_jump_bounded_budget_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J^2):=by
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤M:=fun n x=>inputMollified_bound hmf hM n x
  have hAE:∀ᵐx:Plane∂volume,∀i:Time N,Tendsto
      (fun n=>euclideanPlaneAnnulus K (inputMollified f n) (r i) R x) atTop
      (𝓝 (euclideanPlaneAnnulus K f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>actual_inputMollified_annulus_ae_limit hmK hK hmf hM (hr0 i)
  apply actual_jump_L2_ae_limit volume (fun n x i=>euclideanPlaneAnnulus K (inputMollified f n) (r i) R x)
    (fun x i=>euclideanPlaneAnnulus K f (r i) R x)
    (fun n i=>euclideanPlaneAnnulus_measurable hmK hK (hg n) (hBound n) (hr0 i)) hAE hlam
  intro n
  have hI:∫⁻x,ENNReal.ofReal (‖inputMollifiedSchwartz hmf hM n x‖^2)≤ENNReal.ofReal (J^2):=
    (actual_inputMollified_L2_contraction hmf n).trans hInput
  exact actual_planar_unit_jump_all_radii_L2 hmK hZero hMod r hr hr0 R hR (inputMollifiedSchwartz hmf hM n) hJ hlam hI

/-- Actual uniform estimate with the exact input squared norm and no
auxiliary positive budget, for all bounded measurable planar data. -/
theorem actual_planar_unit_jump_bounded_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let F:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^2)
  have hP:0<planarUnitJumpBudget:=by
    unfold planarUnitJumpBudget
    have h:=longUnitJumpBudget_pos
    exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<48*longUnitJumpBudget^2 by positivity)).trans_le le_self_add)))
  by_cases hF:F=⊤
  · change _≤planarUnitJumpBudget*F
    rw [hF,ENNReal.mul_top hP.ne']
    exact le_top
  let J:ℕ→ℝ:=fun n=>Real.sqrt (F.toReal+1/((n:ℝ)+1))
  have hJ:∀n,0<J n:=fun n=>Real.sqrt_pos.mpr (by positivity)
  have hEq:∀n,J n^2=F.toReal+1/((n:ℝ)+1):=fun n=>Real.sq_sqrt (by positivity)
  have hI:∀n,F≤ENNReal.ofReal (J n^2):=by
    intro n
    rw [hEq,←ENNReal.ofReal_toReal hF,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((n:ℝ)+1) by positivity))
  have hAll:∀n,ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J n^2):=fun n=>
    actual_planar_unit_jump_bounded_budget_L2 hmK hZero hMod r hr hr0 R hR hmf hM (hJ n) hlam (hI n)
  have hT:Tendsto (fun n=>planarUnitJumpBudget*ENNReal.ofReal (J n^2)) atTop (𝓝 (planarUnitJumpBudget*F)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun n:ℕ=>F.toReal+1/((n:ℝ)+1)) atTop (𝓝 F.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add F.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hF] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr planarUnitJumpBudget_finite)
  exact ge_of_tendsto hT (Eventually.of_forall hAll)
end
end R324
