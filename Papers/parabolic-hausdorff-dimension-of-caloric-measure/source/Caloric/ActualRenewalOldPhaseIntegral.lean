import Caloric.ActualRenewalActiveClockMeasure

/-! Integrate out newest phase from a genuinely newest-independent
test on the actual full environment. Factored from the bigger
weighted energy theorem to avoid large elaboration. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

theorem renewalOldPhaseIntegral {n m:ℕ}(hm:m≤n)
    (F:RenewalFamily (n+1)→ℝ≥0∞)(hF:Measurable F)
    (hInd:∀ p g w w',F (renewalNormalizedFullClock hm p g w)=
      F (renewalNormalizedFullClock hm p g w'))(w₀:RenewalPhase):
    (∫⁻p,∫⁻g,F (renewalNormalizedFullClock hm p g w₀)∂renewalEnvironment (n-m)
      ∂renewalEnvironment m)=∫⁻w,F w∂renewalEnvironment (n+1):=by
  let A:=renewalEnvironment m
  let B:=renewalEnvironment (n-m)
  let V:=renewalEnvironment (n+1-m)
  let U:=renewalClockMeasure
  have hSec(p:RenewalFamily m):
      (∫⁻g,F (renewalNormalizedFullClock hm p g w₀)∂B)=
        ∫⁻v,F (renewalPrefixTailJoin hm (p,v))∂V:=by
    let G:RenewalFamily (n+1-m)→ℝ≥0∞:=fun v=>F (renewalPrefixTailJoin hm (p,v))
    let E:RenewalFamily (n-m)×RenewalPhase→RenewalFamily (n+1-m):=
      fun v=>renewalExtendActiveTail hm v.1 v.2
    have hG:Measurable G:=hF.comp ((renewalPrefixTailJoin hm).measurable.comp
      (measurable_const.prodMk measurable_id))
    have hE:MeasurePreserving E (B.prod U) V:=renewalExtendActiveTail_measurePreserving hm
    change _=∫⁻v,G v∂V
    rw [←hE.map_eq,lintegral_map hG hE.measurable]
    change _=∫⁻v,(G∘E) v∂B.prod U
    rw [lintegral_prod _ (hG.comp hE.measurable).aemeasurable]
    apply lintegral_congr
    intro g
    have he(w:RenewalPhase):G (E (g,w))=F (renewalNormalizedFullClock hm p g w₀):=
      hInd p g w w₀
    change _=∫⁻w,G (E (g,w))∂U
    simp_rw [he,lintegral_const,measure_univ,mul_one]
  change (∫⁻p,∫⁻g,F (renewalNormalizedFullClock hm p g w₀)∂B∂A)=_
  calc
    _=∫⁻p,∫⁻v,F (renewalPrefixTailJoin hm (p,v))∂V∂A:=lintegral_congr hSec
    _=∫⁻v,F (renewalPrefixTailJoin hm v)∂A.prod V:=
      (lintegral_prod _ (hF.comp (renewalPrefixTailJoin hm).measurable).aemeasurable).symm
    _=_:=(renewalPrefixTailJoin_lintegral hm F).symm

end Caloric.Actual
