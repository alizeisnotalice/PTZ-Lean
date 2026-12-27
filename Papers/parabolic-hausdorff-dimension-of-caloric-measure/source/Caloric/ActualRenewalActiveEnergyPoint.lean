import Caloric.ActualRenewalOldPhaseIntegral

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 800000

theorem renewalNormalizedFullClock_jointMeasurable {n m:ℕ}(hm:m≤n)(w₀:RenewalPhase):
    Measurable (fun v:RenewalFamily m×RenewalFamily (n-m)=>
      renewalNormalizedFullClock hm v.1 v.2 w₀):=by
  let T:RenewalFamily m×RenewalFamily (n-m)→RenewalFamily m×RenewalFamily (n+1-m):=
    fun v=>(v.1,renewalExtendActiveTail hm v.2 w₀)
  have hT:Measurable T:=measurable_fst.prodMk
    ((renewalExtendActiveTail_measurable hm).comp (measurable_snd.prodMk measurable_const))
  change Measurable ((renewalPrefixTailJoin hm)∘T)
  exact (renewalPrefixTailJoin hm).measurable.comp hT

theorem renewalNormalizedInputWeight_time_energy {n m:ℕ}(hm:m≤n){d:ℝ≥0}(hd:0<d)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (p:RenewalFamily m)(g:RenewalFamily (n-m))(w₀:RenewalPhase){q:ℝ}(hq:1≤q):
    (∫⁻u,(renewalNormalizedInputWeight hm d f p w₀ (g,u))^q∂volume)=
      (d:ℝ≥0∞)^(q-1)*(∫⁻t,(f (renewalNormalizedFullClock hm p g w₀,t))^q∂volume):=by
  let f':ℝ→ℝ≥0∞:=fun t=>f (renewalNormalizedFullClock hm p g w₀,t)
  have hf':Measurable f':=hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻u,((d:ℝ≥0∞)*f' ((d:ℝ)*u))^q∂volume)=_
  exact actual_time_normalize_energy hd f' hf' hq

theorem renewalActiveOldInput_energy {n m:ℕ}(hm:m≤n)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)(hInd:renewalNewestIndependent f)
    (w₀:RenewalPhase)(q:ℝ):
    (∫⁻p,∫⁻g,∫⁻t,(f (renewalNormalizedFullClock hm p g w₀,t))^q∂volume
      ∂renewalEnvironment (n-m)∂renewalEnvironment m)=
      ∫⁻z,(f z)^q∂renewalParameterLaw n:=by
  let F:RenewalFamily (n+1)→ℝ≥0∞:=fun w=>∫⁻t,(f (w,t))^q∂volume
  have hF:Measurable F:=(hf.pow_const q).lintegral_prod_right'
  have hFI:∀ p g w w',F (renewalNormalizedFullClock hm p g w)=
      F (renewalNormalizedFullClock hm p g w'):=by
    intro p g w w'
    dsimp only [F]
    apply lintegral_congr
    intro t
    exact congrArg (fun a:ℝ≥0∞=>a^q) (renewalNormalizedInput_independent hm f hInd p g w w' t)
  change (∫⁻p,∫⁻g,F (renewalNormalizedFullClock hm p g w₀)∂renewalEnvironment (n-m)
    ∂renewalEnvironment m)=_
  rw [renewalOldPhaseIntegral hm F hF hFI w₀]
  unfold renewalParameterLaw
  exact (lintegral_prod _ (hf.pow_const q).aemeasurable).symm

end Caloric.Actual
