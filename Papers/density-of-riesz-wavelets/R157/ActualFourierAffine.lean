import R157.ActualFrequencyCuts
namespace R157
open Set Filter Real MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {d:ℕ}
def positivePhase (B:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(x:X (d+1)):ℂ:=mFourier k (torusReduction ((B^(-j)) x))
lemma positivePhase_measurable (B:Aut (d+1))(j:ℤ)(k:ZVec (d+1)):Measurable (positivePhase B j k):=
  (mFourier k).continuous.measurable.comp (torusReduction_measurable.comp (B^(-j)).continuous.measurable)
lemma positivePhase_norm (B:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(x:X (d+1)):‖positivePhase B j k x‖=1:=by
  have H:=latticeChar_norm (-k) ((B^(-j)) x)
  simpa only [latticeChar,neg_neg,positivePhase] using H

def actualFourierAffine (B:Aut (d+1))(j:ℤ)(k:ZVec (d+1)):FreqL2 (d+1)→ₗᵢ[ℂ]FreqL2 (d+1):=
  (unitPhaseAct (positivePhase_measurable B j k) (positivePhase_norm B j k)).comp
    (normalizedLinearAct (B^(-j))).toLinearIsometry
lemma actualFourierAffine_ae (B:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(F:FreqL2 (d+1)):
    actualFourierAffine B j k F=ᵐ[volume] fun x=>(Real.sqrt ((detAbs B)^(-j)):ℂ)*
      F ((B^(-j)) x)*positivePhase B j k x:=by
  have h1:=unitPhaseAct_ae (positivePhase_measurable B j k) (positivePhase_norm B j k) (normalizedLinearAct (B^(-j)) F)
  have h2:=normalizedLinearAct_ae (B^(-j)) F
  exact h1.trans (h2.mono (fun x hx=>by
    change positivePhase B j k x*normalizedLinearAct (B^(-j)) F x=_
    change _=(Real.sqrt ((detAbs B)^(-j)):ℂ)*F ((B^(-j)) x)*positivePhase B j k x
    rw [hx,detAbs_zpow]
    ring))

end
end R157
