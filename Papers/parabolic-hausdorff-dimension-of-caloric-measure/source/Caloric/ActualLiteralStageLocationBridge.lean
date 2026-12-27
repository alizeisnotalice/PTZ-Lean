import Caloric.ActualRenewalLiteralStageDomination
import Caloric.ActualRenewalNormalizedLabelKernel

/-! The actual prior-stage canonical location has true support in
each physical child group after any retained-prefix normalization.
No support condition on the arbitrary conditional density remains. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

theorem actualLiteralStage_normalized_support {n m k B:ℕ}(hm:m≤n)(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3){d:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    (p:RenewalFamily m)(v:RenewalFamily (n-m)×(ℝ×(Fin k→Bool))):
    let C:=renewalPhysicalCantor ρ
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    let K(e:Fin k→Bool):=actualLiteralStageLocation (n:=n) hB ha hρ (by linarith) hC η e
    ∀ᵐx∂renewalNormalizedLabelInput hm d K C (renewalLiteralRep ρ) p w₀ v,
      x∈actualSpatialGroup ρ v.2.2:=by
  intro C hC K
  exact renewalNormalizedLabelInput_support hm d K hC.measurableSet (renewalLiteralRep ρ) p w₀
    (renewalLiteralGroup ρ) (renewalLiteralGroup_subset ρ)
    (fun i v=>actualLiteralStageLocation_support hB ha hρ (by linarith) hC η i v)
    (actualSpatialGroup ρ) (fun i=>(actualSpatialGroup_compact hρ (by linarith) i).isClosed.measurableSet)
    (fun i x hx=>renewalLiteralGroup_normalized hρ hd i hx) v

end Caloric.Actual
