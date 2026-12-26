import R324.ActualPrincipalValueAllLp
import R324.ActualSourceDisjoint
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
/-- Literal complete source theorem, for complex or real inputs, every
real 1<p<∞ and q>2, all d=n+2, actual mean-zero angular LlogL
Luxemburg norm and true arbitrarily separated real radius intervals.
The three p-th moment constants are finite and independent of d;
maximal, jump and principal constants depend on p alone. -/
theorem R324_Theorem2_1_all_p {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤){q:ℝ}(hq:2<q):
    let B:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p)
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))≤sourceMaxCp p*B∧
    (∫⁻x,(sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))≤sourceVariationCp p q*B∧
    (∀lam>0,(∫⁻x,(ENNReal.ofReal (lam^2)*sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))≤sourceJumpCp p*B)∧
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^p))≤sourceMaxCp p*B∧
      Tendsto (fun r:ℝ=>∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^p)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · rw [←mul_assoc]
    exact actual_Lp_max_Luxemburg hp hmΩ hmf hZero hΩ hF
  · rw [←mul_assoc]
    exact (lintegral_mono fun x=>ENNReal.rpow_le_rpow
      (sourceDisjointVariationSq_le_allPositive (fun r=>actualAngularTail Ω f r x) (by linarith:0<q))
      (by positivity:0≤p/2)).trans (actual_Lp_variation_Luxemburg hp hmΩ hmf hZero hΩ hF hq)
  · intro lam hlam
    rw [←mul_assoc]
    exact (lintegral_mono fun x=>ENNReal.rpow_le_rpow
      (mul_le_mul_left' (sourceDisjointJumpCount_le_allPositive (fun r=>actualAngularTail Ω f r x) lam) _)
      (by positivity:0≤p/2)).trans (actual_Lp_jump_Luxemburg hp hmΩ hmf hZero hΩ hF hlam)
  · simpa only [mul_assoc] using actual_Lp_source_principal_strong_tail hp hmΩ hmf hZero hΩ hF

def sourceNormCpq (p q:ℝ):ℝ≥0∞:=(sourceMaxCp p)^(1/p)+(sourceVariationCp p q)^(1/p)+(sourceJumpCp p)^(1/p)
lemma sourceNormCpq_finite {p q:ℝ}(hp:1<p):sourceNormCpq p q≠⊤:=by
  unfold sourceNormCpq
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) (sourceMaxCp_finite p),
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (sourceVariationCp_finite p q)⟩,ENNReal.rpow_ne_top_of_nonneg (by positivity) (sourceJumpCp_finite hp)⟩
/-- Exact summed norms and supremum in λ in published equation (2). -/
theorem R324_Theorem2_1_eq2_all_p {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))^(1/p)+
      (∫⁻x,(sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))^(1/p)+
      (⨆lam:{lam:ℝ // 0<lam},(∫⁻x,(ENNReal.ofReal (lam.val^2)*sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))^(1/p))
      ≤sourceNormCpq p q*ENNReal.ofReal (angularLuxemburgNorm Ω)*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  have h:=R324_Theorem2_1_all_p hp hmΩ hmf hZero hΩ hF hq
  dsimp only at h
  obtain ⟨hM,hV,hJ,hPV⟩:=h
  let B:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p)
  have hb:B^(1/p)=ENNReal.ofReal (angularLuxemburgNorm Ω)*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
    unfold B
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.ofReal_rpow_of_nonneg (angularLuxemburgNorm_nonneg hΩ) (by linarith),
      ←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,mul_comm]
  have hSum:∀C:ℝ≥0∞,(C*B)^(1/p)=C^(1/p)*B^(1/p):=fun C=>ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hM':(∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))^(1/p)≤(sourceMaxCp p)^(1/p)*B^(1/p):=
    (ENNReal.rpow_le_rpow hM (by positivity)).trans_eq (hSum _)
  have hV':(∫⁻x,(sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))^(1/p)≤
      (sourceVariationCp p q)^(1/p)*B^(1/p):=(ENNReal.rpow_le_rpow hV (by positivity)).trans_eq (hSum _)
  have hJ':(⨆lam:{lam:ℝ // 0<lam},(∫⁻x,(ENNReal.ofReal (lam.val^2)*sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))^(1/p))≤
      (sourceJumpCp p)^(1/p)*B^(1/p):=by
    apply iSup_le
    intro lam
    exact (ENNReal.rpow_le_rpow (hJ lam lam.prop) (by positivity)).trans_eq (hSum _)
  exact (add_le_add (add_le_add hM' hV') hJ').trans_eq (by rw [hb];unfold sourceNormCpq;ring)
end
end R324
