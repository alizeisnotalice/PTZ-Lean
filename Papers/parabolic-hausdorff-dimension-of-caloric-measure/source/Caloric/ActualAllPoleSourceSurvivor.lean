import Caloric.ActualAllPoleSurvivorPositive
import Caloric.ActualAllPoleInitialStage

/-! Actual Cantor nullity and positive reference survivor for
the original source normalization. Strictly below the main
all-pole theorem: the true Markov entrance transfer requires
the original final selected dynamic obstacle and null target.
Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000

theorem actualPhysicalCantor_null {ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8):
    (volume:Measure (Spatial 1)) (renewalPhysicalCantor ρ)=0:=by
  have he:=renewalNormalizedCarrier_cantor_eq (k:=1) hρ (d:=1) (by norm_num)
  have hId:renewalNormalizedCarrier 1 (renewalPhysicalCantor ρ)=renewalPhysicalCantor ρ:=by
    ext x
    change √((1:ℝ≥0):ℝ)•x∈renewalPhysicalCantor ρ↔x∈renewalPhysicalCantor ρ
    norm_num
  rw [←hId,he]
  exact actualRescaledCantor_null (k:=1) (by omega) hρ hSmall

theorem actualAllPoleSource_static_survivor {M:ℕ}(hM:19≤M)(T:ℝ≥0):
    (volume:Measure (Spatial 1))≪allPoleStaticSurvivor (renewalPhysicalCantor (contractRho M))
      (renewalPhysicalCantor_compact (sourceListRho_bounds hM).1.le
        (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith)).isClosed T:=
  allPoleStaticSurvivor_dominates_volume _
    (renewalPhysicalCantor_nonempty _)
    (actualPhysicalCantor_null (sourceListRho_bounds hM).1 (sourceListRho_bounds hM).2.1) T

end Caloric.Actual
