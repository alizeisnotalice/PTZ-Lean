import R324.ActualPlanarAllRadiiMaxL2
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000

lemma finiteAnnulusMaxSq_measurable {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){N:ℕ}(r:Time N→ℝ)(hr0:∀i,0<r i):
    Measurable (finiteAnnulusMaxSq K f r):=by
  unfold finiteAnnulusMaxSq
  have h:∀S:Finset (Interval N),Measurable (fun x=>S.sup (fun p=>ENNReal.ofReal (‖euclideanPlaneAnnulus K f (r p.1) (r p.2) x‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Plane=>(0:ℝ≥0∞)))
    | @insert p S hp ih=>
      simp_rw [Finset.sup_insert]
      exact ((euclideanPlaneAnnulus_measurable hmK hK hmf hM (hr0 p.1)).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _

theorem actual_planar_unit_max_bounded_budget_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {J:ℝ}(hJ:0<J)(hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteAnnulusMaxSq K f r x)≤planarUnitMaxBudget*ENNReal.ofReal (J^2):=by
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤M:=fun n x=>inputMollified_bound hmf hM n x
  have hAE:∀ᵐx:Plane∂volume,∀p:Interval N,Tendsto
      (fun n=>euclideanPlaneAnnulus K (inputMollified f n) (r p.1) (r p.2) x) atTop
      (𝓝 (euclideanPlaneAnnulus K f (r p.1) (r p.2) x)):=by
    rw [Filter.eventually_all]
    exact fun p=>actual_inputMollified_annulus_ae_limit hmK hK hmf hM (hr0 p.1)
  let F:ℕ→Plane→ℝ≥0∞:=fun n=>finiteAnnulusMaxSq K (inputMollified f n) r
  have hF:∀n,Measurable (F n):=fun n=>finiteAnnulusMaxSq_measurable hmK hK (hg n) (hBound n) r hr0
  have hP:∀ᵐx:Plane∂volume,finiteAnnulusMaxSq K f r x≤liminf (fun n=>F n x) atTop:=by
    filter_upwards [hAE] with x hx
    unfold finiteAnnulusMaxSq
    apply Finset.sup_le
    intro p hp
    have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx p).norm.pow 2)
    rw [←ht.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n=>Finset.le_sup (f:=fun q:Interval N=>ENNReal.ofReal
      (‖euclideanPlaneAnnulus K (inputMollified f n) (r q.1) (r q.2) x‖^2)) (Finset.mem_univ p))
  refine (lintegral_mono_ae hP).trans ((lintegral_liminf_le hF).trans ?_)
  have hAll:∀n,(∫⁻x,F n x)≤planarUnitMaxBudget*ENNReal.ofReal (J^2):=by
    intro n
    have hI:∫⁻x,ENNReal.ofReal (‖inputMollifiedSchwartz hmf hM n x‖^2)≤ENNReal.ofReal (J^2):=
      (actual_inputMollified_L2_contraction hmf n).trans hInput
    exact actual_planar_unit_max_all_pairs_class_L2 hmK hZero hMod r hr hr0
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ hI
  exact (liminf_le_liminf (Eventually.of_forall hAll)).trans_eq (liminf_const _)

theorem actual_planar_unit_max_bounded_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M):
    (∫⁻x,finiteAnnulusMaxSq K f r x)≤planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let F:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^2)
  by_cases hF:F=⊤
  · change _≤planarUnitMaxBudget*F
    rw [hF,ENNReal.mul_top planarUnitMaxBudget_pos.ne']
    exact le_top
  let J:ℕ→ℝ:=fun n=>Real.sqrt (F.toReal+1/((n:ℝ)+1))
  have hJ:∀n,0<J n:=fun n=>Real.sqrt_pos.mpr (by positivity)
  have hEq:∀n,J n^2=F.toReal+1/((n:ℝ)+1):=fun n=>Real.sq_sqrt (by positivity)
  have hI:∀n,F≤ENNReal.ofReal (J n^2):=by
    intro n
    rw [hEq,←ENNReal.ofReal_toReal hF,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((n:ℝ)+1) by positivity))
  have hAll:∀n,(∫⁻x,finiteAnnulusMaxSq K f r x)≤planarUnitMaxBudget*ENNReal.ofReal (J n^2):=fun n=>
    actual_planar_unit_max_bounded_budget_L2 hmK hZero hMod r hr hr0 hmf hM (hJ n) (hI n)
  have hT:Tendsto (fun n=>planarUnitMaxBudget*ENNReal.ofReal (J n^2)) atTop (𝓝 (planarUnitMaxBudget*F)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun n:ℕ=>F.toReal+1/((n:ℝ)+1)) atTop (𝓝 F.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add F.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hF] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr planarUnitMaxBudget_finite)
  exact ge_of_tendsto hT (Eventually.of_forall hAll)
end
end R324
