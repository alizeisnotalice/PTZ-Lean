import R324.ActualPlanarBoundedMaxL2
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def finiteRawAnnulusMaxSq (K:Circle→ℂ)(g:Vec 2→ℂ){N:ℕ}(r:Time N→ℝ)(x:Vec 2):ℝ≥0∞:=
  Finset.univ.sup (fun p:Interval N=>ENNReal.ofReal (‖planeAnnulus K g (r p.1) (r p.2) x‖^2))
lemma finiteRawAnnulusMaxSq_measurable {K:Circle→ℂ}{g:Vec 2→ℂ}(hmK:Measurable K)(hmg:Measurable g)
    {N:ℕ}(r:Time N→ℝ):Measurable (finiteRawAnnulusMaxSq K g r):=by
  unfold finiteRawAnnulusMaxSq
  have h:∀S:Finset (Interval N),Measurable (fun x=>S.sup (fun p=>ENNReal.ofReal
    (‖planeAnnulus K g (r p.1) (r p.2) x‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Vec 2=>(0:ℝ≥0∞)))
    | @insert p S hp ih=>
      simp_rw [Finset.sup_insert]
      exact ((planeAnnulus_measurable hmK hmg (r p.1) (r p.2)).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _

lemma actual_euclideanPlaneAnnulus_eq_all {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){u v:ℝ}(hu:0<u)(x:Plane):
    euclideanPlaneAnnulus K f u v x=planeAnnulus K (fun y=>f ((WithLp.equiv 2 (Fin 2→ℝ)).symm y))
      u v ((WithLp.equiv 2 (Fin 2→ℝ)) x):=by
  by_cases h:u≤v
  · exact actual_euclideanPlaneAnnulus_eq hmK hK hmf hM hu h x
  · have he:Set.Ioc u v=∅:=Set.Ioc_eq_empty (not_lt_of_ge (le_of_not_ge h))
    simp [euclideanPlaneAnnulus,weightedRadialIntegral,planeAnnulus,radialResponse,he]

theorem actual_planar_unit_max_raw_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M):
    (∫⁻x,finiteRawAnnulusMaxSq K g r x)≤planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_equiv (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have he:∀i j x,euclideanPlaneAnnulus K f (r i) (r j) x=planeAnnulus K g (r i) (r j) (e x):=by
    intro i j x
    rw [actual_euclideanPlaneAnnulus_eq_all hmK hK hmf hfB (hr0 i) x]
    congr 1
  have h:=actual_planar_unit_max_bounded_L2 hmK hZero hMod r hr hr0 hmf hfB
  have heF:∀x,finiteAnnulusMaxSq K f r x=finiteRawAnnulusMaxSq K g r (e x):=by
    intro x
    unfold finiteAnnulusMaxSq finiteRawAnnulusMaxSq
    simp_rw [he]
  simp_rw [heF] at h
  let F:Vec 2→ℝ≥0∞:=finiteRawAnnulusMaxSq K g r
  let G:Vec 2→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖g x‖^2)
  have hF:Measurable F:=finiteRawAnnulusMaxSq_measurable hmK hmg r
  have hG:Measurable G:=hmg.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x:Plane,F (e x))≤planarUnitMaxBudget*(∫⁻x:Plane,G (e x)) at h
  rw [←lintegral_map hF hMP.measurable,←lintegral_map hG hMP.measurable,hMP.map_eq] at h
  exact h

lemma finiteRawAnnulusMaxSq_scale (K:Circle→ℂ)(g:Vec 2→ℂ){N:ℕ}(r:Time N→ℝ)(x:Vec 2){c:ℝ}(hc:0≤c):
    finiteRawAnnulusMaxSq (fun z=>c•K z) g r x=ENNReal.ofReal (c^2)*finiteRawAnnulusMaxSq K g r x:=by
  unfold finiteRawAnnulusMaxSq
  simp_rw [planeAnnulus_kernel_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖planeAnnulus K g (r p.1) (r p.2) x‖^2)
  let C:=ENNReal.ofReal (c^2)
  have h:∀S:Finset (Interval N),S.sup (fun p=>C*F p)=C*S.sup F:=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp
    | @insert p S hp ih=>
      rw [Finset.sup_insert,Finset.sup_insert,ih]
      rcases le_total (F p) (S.sup F) with h|h
      · rw [max_eq_right h,max_eq_right (mul_le_mul_left' h _)]
      · rw [max_eq_left h,max_eq_left (mul_le_mul_left' h _)]
  exact h _

/-- Genuine strong p=2 maximal estimate over arbitrary finite sets of
inner and outer positive radii, every bounded measurable raw-plane datum,
true mean-zero angular LlogL normalized at arbitrary scale. -/
theorem actual_planar_max_raw_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0){A:ℝ}(hA:0<A)(hMod:orliczModular circleProb K A≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M):
    (∫⁻x,finiteRawAnnulusMaxSq K g r x)≤
      planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  let Q:Circle→ℂ:=fun z=>A⁻¹•K z
  have hmQ:Measurable Q:=measurable_const.smul hmK
  have hQ0:∫z,Q z ∂circleProb=0:=by unfold Q;rw [integral_smul,hZero,smul_zero]
  have hQM:orliczModular circleProb Q 1≤1:=by
    unfold orliczModular at *
    simpa only [Q,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),div_one,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hMod
  have h:=actual_planar_unit_max_raw_L2 hmQ hQ0 hQM r hr hr0 hmg hM
  have he:∀x,finiteRawAnnulusMaxSq Q g r x=ENNReal.ofReal (A⁻¹^2)*finiteRawAnnulusMaxSq K g r x:=
    fun x=>finiteRawAnnulusMaxSq_scale K g r x (inv_nonneg.mpr hA.le)
  simp_rw [he] at h
  rw [lintegral_const_mul _ (finiteRawAnnulusMaxSq_measurable hmK hmg r)] at h
  have hC:ENNReal.ofReal (A⁻¹^2)*ENNReal.ofReal (A^2)=1:=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    have he:(A⁻¹)^2*A^2=1:=by field_simp
    rw [he,ENNReal.ofReal_one]
  apply (ENNReal.mul_le_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0<A⁻¹^2 by positivity))) ENNReal.ofReal_ne_top).1
  calc
    _≤planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=h
    _=ENNReal.ofReal (A⁻¹^2)*(planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖g x‖^2))) :=by
      rw [show ENNReal.ofReal (A⁻¹^2)*(planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖g x‖^2)))=
        (ENNReal.ofReal (A⁻¹^2)*ENNReal.ofReal (A^2))*(planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖g x‖^2))) by ring,hC,one_mul]
end
end R324
