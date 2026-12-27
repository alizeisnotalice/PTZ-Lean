import Caloric.ActualRenewalActiveEnergyPoint

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 800000

theorem renewalNormalizedInputWeight_energy {n m:ℕ}(hm:m≤n){d:ℝ≥0}(hd:0<d)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)(hInd:renewalNewestIndependent f)
    (w₀:RenewalPhase){q:ℝ}(hq:1≤q):
    (∫⁻p,∫⁻g,∫⁻u,(renewalNormalizedInputWeight hm d f p w₀ (g,u))^q∂volume
      ∂renewalEnvironment (n-m)∂renewalEnvironment m)=
      (d:ℝ≥0∞)^(q-1)*
        ∫⁻z,(f z)^q∂renewalParameterLaw n:=by
  let c:ℝ≥0∞:=(d:ℝ≥0∞)^(q-1)
  let F:RenewalFamily (n+1)→ℝ≥0∞:=fun w=>∫⁻t,(f (w,t))^q∂volume
  have hF:Measurable F:=(hf.pow_const q).lintegral_prod_right'
  let G:RenewalFamily m×RenewalFamily (n-m)→ℝ≥0∞:=fun v=>
    F (renewalNormalizedFullClock hm v.1 v.2 w₀)
  have hG:Measurable G:=hF.comp (renewalNormalizedFullClock_jointMeasurable hm w₀)
  change _=c*_
  calc
    _=∫⁻p,∫⁻g,c*G (p,g)∂renewalEnvironment (n-m)∂renewalEnvironment m:=by
      apply lintegral_congr
      intro p
      apply lintegral_congr
      intro g
      exact renewalNormalizedInputWeight_time_energy hm hd f hf p g w₀ hq
    _=∫⁻p,c*(∫⁻g,G (p,g)∂renewalEnvironment (n-m))∂renewalEnvironment m:=by
      apply lintegral_congr
      intro p
      exact lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))
    _=c*(∫⁻p,∫⁻g,G (p,g)∂renewalEnvironment (n-m)∂renewalEnvironment m):=
      lintegral_const_mul _ hG.lintegral_prod_right'
    _=_:=congrArg (fun x:ℝ≥0∞=>c*x) (renewalActiveOldInput_energy hm f hf hInd w₀ q)
end Caloric.Actual
