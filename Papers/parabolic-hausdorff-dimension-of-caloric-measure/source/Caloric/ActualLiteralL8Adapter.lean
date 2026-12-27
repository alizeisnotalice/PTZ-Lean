import Caloric.ActualNormalizedForeignTV
import Caloric.ActualLiteralPropositionTwoRows

/-! Actual row-II/row-I conditional TV entrypoint. The
remaining b2 premise is the actual all-representatives vs
compact finite-hit time-and-label law, averaged over the
true fresh stationary clock. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real

def actualSourceB2Comparison (M:ℕ)(hM:19≤M):Prop:=
  ∀k (i:Fin (k+1)→Bool)(s:RenewalReleaseState),s.2∈actualSpatialGroup (contractRho M) i→
    (∫⁻w,signedMeasureTV
      (actualNormalizedAllRepsOutput (contractRho M) ((i,s),w))
      (actualNormalizedCompactOutput (sourceListRho_bounds hM).1
        (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith) ((i,s),w))∂renewalClockMeasure)
    ≤ENNReal.ofReal (contractB2 M)

theorem actualSourceAveragedTV_after_b2 {M:ℕ}(hM:19≤M)(hB2:actualSourceB2Comparison M hM):
    actualSourceAveragedTV M hM:=
  actualNormalized_total_after_b2 hM hB2

end Caloric.Actual
