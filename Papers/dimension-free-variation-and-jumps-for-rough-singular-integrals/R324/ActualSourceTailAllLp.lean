import R324.ActualSourceDisjointAllLp
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2900000
variable {n:ℕ}
/-- Actual outer radius limit for every real ε>0 on one common
full-measure set, together with exact path variation/jump identities.
No choice of a single countable set of ε is needed in the conclusion. -/
theorem R324_Theorem2_1_tail_all_p {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    ∀ᵐx:Vec (n+2)∂volume,
      (∀r>0,Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (actualAngularTail Ω f r x)))∧
      (∀q:ℝ,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q=actualFullAngularVariationSq Ω f q x)∧
      (∀lam:ℝ,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam=actualFullAngularJumpCount Ω f lam x)∧
      ∃P:ℂ,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 P):=by
  obtain ⟨A,hA⟩:=hΩ
  let L:=((∫⁻x,ENNReal.ofReal (‖f x‖^p)).toReal+1)^(1/p)
  have hL:0<L:=Real.rpow_pos_of_pos (by positivity) _
  have hI:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p):=by
    unfold L
    rw [←Real.rpow_mul (by positivity),show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],
      Real.rpow_one,←ENNReal.ofReal_toReal hF.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact actual_Lp_infinite_tail_path hp hmΩ hmf hZero hA.1 hL hA.2 hI
end
end R324
