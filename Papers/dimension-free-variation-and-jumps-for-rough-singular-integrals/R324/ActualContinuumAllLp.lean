import R324.ActualAngularLocalGoodLp
import R324.ActualAngularFiniteAllLp
import R324.ActualContinuumMJV
import R324.ActualAllPSourceBudgets
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
theorem actual_Lp_full_variation {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(actualFullAngularVariationSq Ω f q x)^(p/2))≤ENNReal.ofReal ((4*planarAllC 1 p q*A*L)^p):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridVariationSq (a x) q m
  have hg:=actual_angularLocalGood_ae_Lp hmΩ hΩ hmf hp (hInput.trans_lt ENNReal.ofReal_lt_top)
  have he:∀ᵐx:Vec (n+2)∂volume,(actualFullAngularVariationSq Ω f q x)^(p/2)=⨆m,(F m x)^(p/2):=by
    filter_upwards [hg] with x hx
    change (allPositiveVariationSq (a x) q)^(p/2)=_
    rw [allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by linarith:0<q),rpow_iSup_positive (by positivity:0<p/2)]
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _
  rw [lintegral_iSup (fun m=>(hM m).pow_const (p/2)) (fun m k hmk x=>ENNReal.rpow_le_rpow
    (gridVariationSq_mono (a x) (by linarith:0<q) hmk) (by positivity))]
  apply iSup_le
  intro m
  let R:=radialGrid m (Fin.last (radialGridN m))+1
  have hR:∀i:Time (radialGridN m),0<radialGrid m i∧radialGrid m i<R:=fun i=>⟨radialGrid_pos m i,
    lt_of_le_of_lt ((radialGrid_strictMono m).monotone (Fin.le_last i)) (lt_add_one _)⟩
  have hEq:∀ᵐx:Vec (n+2)∂volume,(F m x)^(p/2)=(finiteVariationPower (fun i=>angularTruncation Ω f (radialGrid m i) R x) q)^(p/q):=by
    filter_upwards [hg] with x hx
    unfold F gridVariationSq a
    rw [finiteVariationPower_congr_differences _ _ q (actual_signedTail_truncation_diff_norm hx (radialGrid m) (radialGrid_strictMono m).monotone R hR),
      ←ENNReal.rpow_mul,show 2/q*(p/2)=p/q by ring]
  rw [lintegral_congr_ae hEq]
  exact actual_Lp_finite_variation hp hq (radialGrid m) R (radialGrid_strictMono m).monotone hR hmΩ hmf hZero hA hL hMod hInput

theorem actual_Lp_full_jump {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(ENNReal.ofReal (lam^2)*actualFullAngularJumpCount Ω f lam x)^(p/2))≤
      jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p q*A*L)^p):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridJumpCount (a x) lam m
  let c:=ENNReal.ofReal (lam^2)
  have hg:=actual_angularLocalGood_ae_Lp hmΩ hΩ hmf hp (hInput.trans_lt ENNReal.ofReal_lt_top)
  have he:∀ᵐx:Vec (n+2)∂volume,(c*actualFullAngularJumpCount Ω f lam x)^(p/2)=⨆m,(c*F m x)^(p/2):=by
    filter_upwards [hg] with x hx
    change (c*allPositiveJumpCount (a x) lam)^(p/2)=_
    rw [allPositiveJumpCount_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) hlam,ENNReal.mul_iSup,
      rpow_iSup_positive (by positivity:0<p/2)]
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>jumpCount_ennreal_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _
  rw [lintegral_iSup (fun m=>(measurable_const.mul (hM m)).pow_const (p/2)) (fun m k hmk x=>ENNReal.rpow_le_rpow
    (mul_le_mul_left' (gridJumpCount_mono (a x) lam hmk) _) (by positivity))]
  apply iSup_le
  intro m
  let R:=radialGrid m (Fin.last (radialGridN m))+1
  have hR:∀i:Time (radialGridN m),0<radialGrid m i∧radialGrid m i<R:=fun i=>⟨radialGrid_pos m i,
    lt_of_le_of_lt ((radialGrid_strictMono m).monotone (Fin.le_last i)) (lt_add_one _)⟩
  have hEq:∀ᵐx:Vec (n+2)∂volume,(c*F m x)^(p/2)=(c*(finiteJumpCount (fun i=>angularTruncation Ω f (radialGrid m i) R x) lam:ℝ≥0∞))^(p/2):=by
    filter_upwards [hg] with x hx
    unfold F gridJumpCount a
    rw [finiteJumpCount_congr_differences _ _ _ (actual_signedTail_truncation_diff_norm hx (radialGrid m) (radialGrid_strictMono m).monotone R hR)]
  rw [lintegral_congr_ae hEq]
  exact actual_Lp_finite_jump hp hq (radialGrid m) R (radialGrid_strictMono m).monotone hR hmΩ hmf hZero hA hL hlam hMod hInput
end
end R324
