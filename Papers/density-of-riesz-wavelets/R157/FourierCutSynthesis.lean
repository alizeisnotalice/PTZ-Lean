import R157.ChartSynthesisIdentity
import R157.ActualFourierAffine
import R157.SharpShearFull
namespace R157
open Set Filter MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators lp
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}{D:DilationData d}{T:TileData D}
def ActualFourierRieszWavelet (B:Aut (d+1))(F:FreqL2 (d+1)):Prop:=
  ∃ U:ℓ²(WaveIndex (d+1),ℂ)≃L[ℂ]FreqL2 (d+1),
    ∀v:WaveIndex (d+1),U (lp.single 2 v 1)=actualFourierAffine B v.1 v.2 F

lemma physicalTileL2Equiv_ae (T:TileData D)(F:FreqL2 (d+1)):
    physicalTileL2Equiv T F=ᵐ[tileChartVolume T]
      fun z=>(scaleAmp D z.1:ℂ)*F (physicalChart T z):=by
  let G:=measureEmbedding_L2_equiv (physicalChart_embedding T) (physicalChart_measurePreserving T) F
  have hG:=measureEmbedding_L2_equiv_apply (physicalChart_embedding T) (physicalChart_measurePreserving T) F
  have hW:physicalTileL2Equiv T F=ᵐ[tileChartVolume T] fun z=>(scaleAmp D z.1:ℂ)*G z:=
    (weighted_L2_mem _ _ (scaleAmpChart_measurable T) (fun z=>scaleAmp_pos D z.1) G).coeFn_toLp
  have hG':G=ᵐ[tileChartVolume T] fun z=>F (physicalChart T z):=
    (weightMeasure_to_base (tileChartVolume T) (scaleAmpChart T) (scaleAmpChart_measurable T)
      (fun z=>scaleAmp_pos D z.1)).ae_le hG
  exact hW.trans (hG'.mono (fun z hz=>by
    change (scaleAmp D z.1:ℂ)*G z=(scaleAmp D z.1:ℂ)*F (physicalChart T z)
    rw [hz]))

lemma chart_reference_affine (T:TileData D)(v:WaveIndex (d+1)):
    physicalTileL2Equiv T (actualFourierAffine D.B v.1 v.2 (waveletReferenceL2 T))=chartAtom T v:=by
  apply Lp.ext
  have h1:=physicalTileL2Equiv_ae T (actualFourierAffine D.B v.1 v.2 (waveletReferenceL2 T))
  have h2:=actualFourierAffine_ae D.B v.1 v.2 (waveletReferenceL2 T)
  have h3:waveletReferenceL2 T=ᵐ[volume] waveletReference T:=(waveletReference_memLp T).coeFn_toLp
  have hChart:QuasiMeasurePreserving (physicalChart T) (tileChartVolume T) volume:=
    (physicalChart_measurePreserving T).quasiMeasurePreserving.mono_left
      (weightMeasure_to_base (tileChartVolume T) (scaleAmpChart T) (scaleAmpChart_measurable T) (fun z=>scaleAmp_pos D z.1))
  have h2':=hChart.ae_eq h2
  have h3':=(hChart |> (dilation_quasi (D.B^(-v.1))).comp).ae_eq h3
  filter_upwards [h1,h2',h3',chartAtom_ae T v] with z h1 h2 h3 h4
  simp only [Function.comp_apply] at h2 h3
  rw [h1,h2,h3,h4]
  exact waveletReference_chart_identity T v z

lemma chart_edited_affine (P:CutWaveletData T)(hMem:MemLp P.h 2 volume)(v:WaveIndex (d+1)):
    physicalTileL2Equiv T (actualFourierAffine D.B v.1 v.2 (hMem.toLp P.h))=
      actualNilpotentChart P (chartAtom T v):=by
  apply Lp.ext
  have h1:=physicalTileL2Equiv_ae T (actualFourierAffine D.B v.1 v.2 (hMem.toLp P.h))
  have h2:=actualFourierAffine_ae D.B v.1 v.2 (hMem.toLp P.h)
  have hChart:QuasiMeasurePreserving (physicalChart T) (tileChartVolume T) volume:=
    (physicalChart_measurePreserving T).quasiMeasurePreserving.mono_left
      (weightMeasure_to_base (tileChartVolume T) (scaleAmpChart T) (scaleAmpChart_measurable T) (fun z=>scaleAmp_pos D z.1))
  have h2':=hChart.ae_eq h2
  have h3':=((dilation_quasi (D.B^(-v.1))).comp hChart).ae_eq hMem.coeFn_toLp
  have hN:=shiftLinear_ae (actualWeightedShiftData P) (chartAtom T v)
  have hRep:measurableLpRep (chartAtom T v)=ᵐ[tileChartVolume T] chartAtomFun T v:=
    (measurableLpRep_ae (chartAtom T v)).trans (chartAtom_ae T v)
  have hS:=shiftFun_ae_congr (actualWeightedShiftData P) (measurableLpRep_measurable _) (chartAtomFun_measurable T v) hRep
  filter_upwards [h1,h2',h3',hN,hS] with z h1 h2 h3 hN hS
  simp only [Function.comp_apply] at h2 h3
  change _ = shiftLinear (actualWeightedShiftData P) (chartAtom T v) z
  rw [h1,h2,h3,hN,hS]
  exact (shiftFun_chartAtom P v z).symm

def actualShearEquiv (P:CutWaveletData T)(δ:ℝ)(hδ:0<δ):ChartL2 T≃L[ℂ]ChartL2 T:=
  ContinuousLinearEquiv.equivOfInverse (shear (actualNilpotentChart P) δ) (inverseShear (actualNilpotentChart P) δ)
    (shear_inverse_left _ (actualNilpotentChart_square_zero P) hδ)
    (shear_inverse_right _ (actualNilpotentChart_square_zero P) hδ)

def actualCutSynthesis (P:CutWaveletData T)(δ:ℝ)(hδ:0<δ):
    ℓ²(WaveIndex (d+1),ℂ)≃L[ℂ]FreqL2 (d+1):=
  (chartBasis T).repr.symm.toContinuousLinearEquiv.trans
    ((actualShearEquiv P δ hδ).trans (physicalTileL2Equiv T).symm.toContinuousLinearEquiv)

theorem actual_cut_synthesis_atoms (P:CutWaveletData T)(hMem:MemLp P.h 2 volume){δ:ℝ}(hδ:0<δ):
    ∀v:WaveIndex (d+1),actualCutSynthesis P δ hδ (lp.single 2 v 1)=
      actualFourierAffine D.B v.1 v.2 (hMem.toLp P.h+(δ:ℂ)•waveletReferenceL2 T):=by
  intro v
  apply (physicalTileL2Equiv T).injective
  change (physicalTileL2Equiv T) ((physicalTileL2Equiv T).symm
      (shear (actualNilpotentChart P) δ ((chartBasis T).repr.symm (lp.single 2 v 1))))=_
  rw [(physicalTileL2Equiv T).apply_symm_apply,(chartBasis T).repr_symm_single]
  simp only [chartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [map_add,map_smul,map_add,map_smul,chart_reference_affine,chart_edited_affine,shear_apply]
  abel

theorem actual_cut_wavelet_riesz (P:CutWaveletData T)(hMem:MemLp P.h 2 volume){δ:ℝ}(hδ:0<δ):
    ActualFourierRieszWavelet D.B (hMem.toLp P.h+(δ:ℂ)•waveletReferenceL2 T):=
  ⟨actualCutSynthesis P δ hδ,actual_cut_synthesis_atoms P hMem hδ⟩

/-- Exact optimal squared bounds of the physical synthesis, transported
through genuine chart isometries rather than an abstract proxy. -/
theorem actual_cut_synthesis_sharp (P:CutWaveletData T){δ:ℝ}(hδ:0<δ):
    let U:=actualCutSynthesis P δ hδ
    let β:=‖actualNilpotentChart P‖
    (∀x,(shearLower β δ)^2*‖x‖^2≤‖U x‖^2∧‖U x‖^2≤(shearUpper β δ)^2*‖x‖^2)∧
    (∀L:ℝ,(∀x,L*‖x‖^2≤‖U x‖^2)→L≤(shearLower β δ)^2)∧
    (∀B:ℝ,(∀x,‖U x‖^2≤B*‖x‖^2)→(shearUpper β δ)^2≤B):=by
  let b:=chartBasis T
  have hNon:chartAtom T ((0,0):WaveIndex (d+1))≠0:=by
    have H:= (chartAtom_orthonormal T).norm_eq_one ((0,0):WaveIndex (d+1))
    exact fun h=>by rw [h,norm_zero] at H;norm_num at H
  letI : Nontrivial (ChartL2 T):=nontrivial_of_ne _ _ hNon
  obtain ⟨h1,h2,h3⟩:=exact_shear_Riesz_bounds (actualNilpotentChart P) (actualNilpotentChart_square_zero P) hδ
  dsimp only
  have he:∀x,‖actualCutSynthesis P δ hδ x‖=‖shear (actualNilpotentChart P) δ (b.repr.symm x)‖:=by
    intro x
    change ‖(physicalTileL2Equiv T).symm (shear _ δ (b.repr.symm x))‖=_
    rw [(physicalTileL2Equiv T).symm.norm_map]
  refine ⟨?_,?_,?_⟩
  · intro x
    simpa [he,b.repr.symm.norm_map] using h1 (b.repr.symm x)
  · intro L hL
    apply h2 L
    intro y
    have H:=hL (b.repr y)
    rw [he,b.repr.symm_apply_apply,b.repr.norm_map] at H
    exact H
  · intro B hB
    apply h3 B
    intro y
    have H:=hB (b.repr y)
    rw [he,b.repr.symm_apply_apply,b.repr.norm_map] at H
    exact H
end
end R157
