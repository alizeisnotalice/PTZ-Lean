import R136.ActualMaxStepDensity
import R136.BVStepDensityUpgrade
import R136.ActualApproxUpperStep
import R136.BVJumpSingular
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- The actual upper approximate value and the two actual jump traces
identify the maximal jump completely at codimension-one almost every point. -/
theorem actualMax_jump_ae {n:ℕ} (hn:1≤n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀ y,0≤g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let U:=actualMaxReal α g
    ∀ᵐ x ∂surfaceMeasure n,
      ((actualJumpCore U).indicator (BVJumpHeight K.mass) x=
        (actualJumpCore g).indicator (fun y=>ENNReal.ofReal (max ((actualApproxUpperRep g y).toReal-U y) 0)) x) ∧
      (x∈actualJumpCore U→K.polar x=G.polar x):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let U:=actualMaxReal α g
  have hUm:Measurable U:=actualMaxReal_measurable hα.le g
  have hUN:∀y,0≤U y:=fun _=>ENNReal.toReal_nonneg
  have hS:=surfaceMeasure_ac_hausdorff n
  filter_upwards [hS.ae_le (actualBV_nonnegative_step_ae hn hm hg hN G),
    hS.ae_le (actualBV_nonnegative_local_step_ae hn hUm hUloc hUN K),
    hS.ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G),
    hS.ae_le (actualJumpSet_eq_continuity_complement_ae hn hUm hUloc hUN K),
    hS.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hm hg.locallyIntegrable G),
    hS.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hUm hUloc K)] with x hx hxU hJ hJU hD hDU
  obtain ⟨a,b,e,he,hab,hE⟩:=hx
  obtain ⟨c,D,f,hf,hcd,hF⟩:=hxU
  let p:=U x
  let q:=max p b
  have hpq:p≤q:=le_max_left _ _
  have hStep:Tendsto (fun r:ℝ=>posBallAvg (stepError U p q x e) x r) (𝓝[>] 0) (𝓝 0):=
    upgrade_step_density_to_strong hUm hUloc x f e c D p q hF
      (fun δ hδ=>actualMax_step_trace_density hα hm hg hN x e he hab hE hδ)
  have hJg:(x∈actualJumpCore g)↔a<b:=by
    constructor
    · intro hx
      by_contra! h
      have hEq:a=b:=le_antisymm hab h
      rw [←hEq] at hE
      have heq:stepError g a a x e=(fun y=>ENNReal.ofReal |g y-a|):=by funext y;simp [stepError]
      rw [heq] at hE
      exact hx ⟨a,hE⟩
    · intro h
      exact Eq.mp hJ ⟨a,b,e,he,h,hE⟩
  have hJu:(x∈actualJumpCore U)↔p<q:=by
    constructor
    · intro hx
      by_contra! h
      have hEq:p=q:=le_antisymm hpq h
      rw [←hEq] at hStep
      have heq:stepError U p p x e=(fun y=>ENNReal.ofReal |U y-p|):=by funext y;simp [stepError]
      rw [heq] at hStep
      exact hx ⟨p,hStep⟩
    · intro h
      exact Eq.mp hJU ⟨p,q,e,he,h,hStep⟩
  have hUp:=actualApproxUpper_eq_step_upper hm x e he hab hE
  have hA:=step_trace_nonneg hm hN x e he hab hE
  have hb:0≤b:=hA.trans hab
  have hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    step_model_finite_value hα.le hA hab hm hg hN x e hE
  have hpa:a≤p:=by
    have H:ENNReal.ofReal a≤posMax α (fun y=>ENNReal.ofReal (g y)) x:=
      (le_add_of_nonneg_right (zero_le _)).trans (step_model_contact_lower hα.le hA hab hm hN x e he hE)
    have HH:ENNReal.ofReal a≤ENNReal.ofReal p:=by
      change ENNReal.ofReal a≤ENNReal.ofReal ((posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal)
      rw [ENNReal.ofReal_toReal hFin]
      exact H
    exact (ENNReal.ofReal_le_ofReal_iff (hUN x)).mp HH
  by_cases h:b≤p
  · have hQ:q=p:=max_eq_left h
    have hNot:x∉actualJumpCore U:=fun hx=>lt_irrefl p (by simpa only [hQ] using hJu.mp hx)
    refine ⟨?_,fun hx=>(hNot hx).elim⟩
    rw [Set.indicator_of_not_mem hNot]
    by_cases hX:x∈actualJumpCore g
    · rw [Set.indicator_of_mem hX,hUp,EReal.toReal_coe,max_eq_right (sub_nonpos.mpr h),ENNReal.ofReal_zero]
    · rw [Set.indicator_of_not_mem hX]
  · have hbp:p<b:=lt_of_not_ge h
    have hQ:q=b:=max_eq_right hbp.le
    have hX:x∈actualJumpCore g:=hJg.mpr (hpa.trans_lt hbp)
    have hpq':p<q:=by rwa [hQ]
    have hY:x∈actualJumpCore U:=hJu.mpr hpq'
    have H:=hD a b e he (hJg.mp hX) hE
    have HH:=hDU p q e he hpq' hStep
    have hHeight:=BVJumpHeight_eq_of_density K.mass x (sub_nonneg.mpr hpq) HH.2
    refine ⟨?_,fun _=>HH.1.trans H.1.symm⟩
    rw [Set.indicator_of_mem hY,Set.indicator_of_mem hX,hHeight,hUp,EReal.toReal_coe,max_eq_left (sub_nonneg.mpr hbp.le),hQ]
end
end R136
