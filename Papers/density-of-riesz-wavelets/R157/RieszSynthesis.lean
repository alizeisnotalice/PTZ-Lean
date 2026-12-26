import R157.FourierCutSynthesis
import R157.SpatialFourierCovariance
import R157.SharpShearFull
namespace R157
open Set Filter MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators lp
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}{D:DilationData d}{T:TileData D}

/-- Exact source Riesz-basis definition using the genuine spatial affine
operators and the actual complete Hilbert coefficient space. -/
def ActualRieszWavelet (A:Aut (d+1))(g:FreqL2 (d+1)):Prop:=
  ∃ U:ℓ²(WaveIndex (d+1),ℂ)≃L[ℂ]FreqL2 (d+1),
    ∀v:WaveIndex (d+1),U (lp.single 2 v 1)=actualSpatialAffine A v.1 v.2 g

lemma spatial_fourier_riesz_equiv (A:Aut (d+1))(g:FreqL2 (d+1)):
    ActualRieszWavelet A g↔ActualFourierRieszWavelet (adjointAut A) (actualFourier _ g):=by
  constructor
  · rintro ⟨U,hU⟩
    refine ⟨U.trans (actualFourier _).toContinuousLinearEquiv,?_⟩
    intro v;change actualFourier _ (U (lp.single 2 v 1))=_
    rw [hU,actual_L2_affine_fourier_covariance]
  · rintro ⟨U,hU⟩
    refine ⟨U.trans (actualFourier _).symm.toContinuousLinearEquiv,?_⟩
    intro v
    change (actualFourier _).symm (U (lp.single 2 v 1))=_
    rw [hU,←actual_L2_affine_fourier_covariance,(actualFourier _).symm_apply_apply]

end
end R157
