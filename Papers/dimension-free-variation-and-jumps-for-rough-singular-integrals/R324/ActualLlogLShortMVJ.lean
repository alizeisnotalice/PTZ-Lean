import R324.ActualShortErrorAllLp
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
variable {N:ℕ}
theorem actual_shortError_abs_max_pointwise {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hmf:Measurable f)(r:Time N→ℝ)(hr0:∀i,0<r i)(S:Finset ℤ)
    (hS:∀i,dyadicFloor (r i)∈S)(x:Plane):
    finiteMaxSq (fun i=>radialShortError K f (r i) x)≤∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2:=by
  apply finiteMaxSq_le
  intro i
  exact (radialShortError_abs_one hmK hmf (hr0 i) x).trans (Finset.single_le_sum (f:=fun j=>(shortAbsAmplitude K ((2:ℝ)^j) f x)^2) (fun _ _=>bot_le) (hS i))

theorem actual_LlogL_unit_short_MVJ_all_p {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {f:Plane→ℂ}(hmf:Measurable f){M p q lam:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p)(hq:2≤q)(hlam:0<lam)
    (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i):
    (∫⁻x,(finiteMaxSq (fun i=>radialShortError K f (r i) x))^(p/2))≤
      (shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)) ∧
    (∫⁻x,(finiteVariation (fun i=>radialShortError K f (r i) x) q)^p)≤
      5^(p/2)*(shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)) ∧
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞))^(p/2))≤
      5^(p/2)*(shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let S:=Finset.univ.image (fun i:Time N=>dyadicFloor (r i))
  have hS:∀i,dyadicFloor (r i)∈S:=fun i=>Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let G:Plane→ℝ≥0∞:=fun x=>(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2)
  have hmG:Measurable G:=(Finset.measurable_sum _ (fun j _=>(shortAbsAmplitude_measurable hmK _ hmf).pow_const (2:ℕ))).pow_const _
  have hG:=actual_short_Lp_LlogL hmK hZero hMod S hmf hM hp
  have hPos:0≤p/2:=by linarith
  refine ⟨(lintegral_mono (fun x=>ENNReal.rpow_le_rpow (actual_shortError_abs_max_pointwise hmK hmf r hr0 S hS x) hPos)).trans hG, ?_,?_⟩
  · have hP:∀x,(finiteVariation (fun i=>radialShortError K f (r i) x) q)^p≤5^(p/2)*G x:=by
      intro x
      have hh:=ENNReal.rpow_le_rpow (actual_shortError_abs_variation_pointwise hmK hK hmf hM r hr hr0 S hS x hq) hPos
      unfold finiteVariation G
      rw [←ENNReal.rpow_mul]
      rw [←ENNReal.rpow_mul,ENNReal.mul_rpow_of_nonneg (5:ℝ≥0∞) _ hPos] at hh
      have he:(2/q)*(p/2)=1/q*p:=by field_simp [ne_of_gt (by linarith:0<q)] <;> ring
      simpa only [he] using hh
    exact (lintegral_mono hP).trans (by rw [lintegral_const_mul _ hmG];exact (mul_le_mul_left' hG _).trans_eq (by ring))
  · have hP:∀x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞))^(p/2)≤5^(p/2)*G x:=by
      intro x
      have hh:=ENNReal.rpow_le_rpow (actual_shortError_abs_jump_pointwise hmK hK hmf hM r hr hr0 S hS x hlam) hPos
      rw [ENNReal.mul_rpow_of_nonneg (5:ℝ≥0∞) _ hPos] at hh
      exact hh
    exact (lintegral_mono hP).trans (by rw [lintegral_const_mul _ hmG];exact (mul_le_mul_left' hG _).trans_eq (by ring))
end
end R324
