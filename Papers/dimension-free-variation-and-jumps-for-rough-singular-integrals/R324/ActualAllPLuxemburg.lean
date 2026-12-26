import R324.ActualInfiniteTailLp
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
def sourceVariationCp (p q:ℝ):ℝ≥0∞:=ENNReal.ofReal ((4*planarAllC 1 p q)^p)
def sourceJumpCp (p:ℝ):ℝ≥0∞:=jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p 3)^p)
lemma sourceVariationCp_finite (p q:ℝ):sourceVariationCp p q≠⊤:=ENNReal.ofReal_ne_top
lemma sourceJumpCp_finite {p:ℝ}(hp:1<p):sourceJumpCp p≠⊤:=ENNReal.mul_ne_top (jumpSumC_finite hp) ENNReal.ofReal_ne_top
theorem actual_Lp_max_Luxemburg {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))≤sourceMaxCp p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p):=by
  apply power_bound_of_all_angular_scales (by linarith:0<p) hΩ (ENNReal.mul_ne_top (sourceMaxCp_finite p) hF.ne)
  intro A hA
  exact (actual_Lp_full_max hmΩ hmf hZero hp hA.1 hA.2 hF).trans_eq (by ring)
theorem actual_Lp_variation_Luxemburg {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤){q:ℝ}(hq:2<q):
    (∫⁻x,(allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))≤
      sourceVariationCp p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p):=by
  apply power_bound_of_all_angular_scales (by linarith:0<p) hΩ (ENNReal.mul_ne_top (sourceVariationCp_finite p q) hF.ne)
  intro A hA
  have h: (∫⁻x,(allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))≤
      (sourceVariationCp p q*ENNReal.ofReal (A^p))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    apply power_bound_of_all_positive_budgets (by linarith:0<p) hF.ne (ENNReal.mul_ne_top (sourceVariationCp_finite p q) ENNReal.ofReal_ne_top)
    intro L hL hI
    refine (actual_Lp_tail_variation hp hq hmΩ hmf hZero hA.1 hL hA.2 hI).trans_eq ?_
    have hG:=planarAllC_pos (1:Fin 3) hp hq
    have hAs:A>0:=hA.1
    unfold sourceVariationCp
    rw [Real.mul_rpow (by positivity) hL.le,Real.mul_rpow (by positivity) hAs.le,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  exact h.trans_eq (by ring)
theorem actual_Lp_jump_Luxemburg {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤){lam:ℝ}(hlam:0<lam):
    (∫⁻x,(ENNReal.ofReal (lam^2)*allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))≤
      sourceJumpCp p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p):=by
  apply power_bound_of_all_angular_scales (by linarith:0<p) hΩ (ENNReal.mul_ne_top (sourceJumpCp_finite hp) hF.ne)
  intro A hA
  have h: (∫⁻x,(ENNReal.ofReal (lam^2)*allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))≤
      (sourceJumpCp p*ENNReal.ofReal (A^p))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    apply power_bound_of_all_positive_budgets (by linarith:0<p) hF.ne (ENNReal.mul_ne_top (sourceJumpCp_finite hp) ENNReal.ofReal_ne_top)
    intro L hL hI
    refine (actual_Lp_tail_jump hp (q:=3) (by norm_num) hmΩ hmf hZero hA.1 hL hlam hA.2 hI).trans_eq ?_
    have hG:=planarAllC_pos (2:Fin 3) hp (q:=3) (by norm_num)
    have hAs:A>0:=hA.1
    unfold sourceJumpCp
    rw [Real.mul_rpow (by positivity) hL.le,Real.mul_rpow (by positivity) hAs.le,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    ring
  exact h.trans_eq (by ring)
end
end R324
