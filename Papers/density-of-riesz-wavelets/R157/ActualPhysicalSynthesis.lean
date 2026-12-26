import R157.RieszSynthesis
import R157.NilpotentBoundReal
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology lp
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}
abbrev CoeffSpace (d:ℕ):=ℓ²(WaveIndex d,ℂ)
variable {A:Aut (d+1)} {D:DilationData d} {T:TileData D}

/-- Actual reference unitary on spatial L². The source uses the
physical torus chart at each scale and the literal lattice affine system. -/
def physicalReferenceSynthesis (A:Aut (d+1))(T:TileData D):
    CoeffSpace (d+1)≃ₗᵢ[ℂ]FreqL2 (d+1):=
  (chartBasis T).repr.symm.trans ((physicalTileL2Equiv T).symm.trans (actualFourier _).symm)

def physicalCutOperator (A:Aut (d+1))(P:CutWaveletData T):
    CoeffSpace (d+1)→L[ℂ]FreqL2 (d+1):=
  (((actualFourier _).symm.toLinearIsometry.toContinuousLinearMap.comp
    (physicalTileL2Equiv T).symm.toLinearIsometry.toContinuousLinearMap).comp
      (actualNilpotentChart P)).comp (chartBasis T).repr.symm.toLinearIsometry.toContinuousLinearMap

def actualPhysicalN (P:CutWaveletData T):CoeffSpace (d+1)→L[ℂ]CoeffSpace (d+1):=
  ((chartBasis T).repr.toLinearIsometry.toContinuousLinearMap.comp (actualNilpotentChart P)).comp
    (chartBasis T).repr.symm.toLinearIsometry.toContinuousLinearMap

lemma physical_reference_synthesis_atoms (hD:D.B=adjointAut A) (v:WaveIndex (d+1)):
    physicalReferenceSynthesis A T (lp.single 2 v 1)=
      actualSpatialAffine A v.1 v.2 ((actualFourier _).symm (waveletReferenceL2 T)):=by
  apply (actualFourier (d+1)).injective
  rw [actual_L2_affine_fourier_covariance,(actualFourier _).apply_symm_apply,←hD]
  change (actualFourier (d+1)) ((actualFourier _).symm
    ((physicalTileL2Equiv T).symm ((chartBasis T).repr.symm (lp.single 2 v 1))))=_
  rw [(actualFourier _).apply_symm_apply,(chartBasis T).repr_symm_single]
  simp only [chartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [←chart_reference_affine T v,(physicalTileL2Equiv T).symm_apply_apply]

lemma physical_cut_operator_atoms (hD:D.B=adjointAut A) (P:CutWaveletData T)(hMem:MemLp P.h 2 volume)(v:WaveIndex (d+1)):
    physicalCutOperator A P (lp.single 2 v 1)=
      actualSpatialAffine A v.1 v.2 ((actualFourier _).symm (hMem.toLp P.h)):=by
  apply (actualFourier (d+1)).injective
  rw [actual_L2_affine_fourier_covariance,(actualFourier _).apply_symm_apply,←hD]
  change (actualFourier (d+1)) ((actualFourier _).symm ((physicalTileL2Equiv T).symm
    (actualNilpotentChart P ((chartBasis T).repr.symm (lp.single 2 v 1)))))=_
  rw [(actualFourier _).apply_symm_apply,(chartBasis T).repr_symm_single]
  simp only [chartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [←chart_edited_affine P hMem v,(physicalTileL2Equiv T).symm_apply_apply]

lemma physical_N_is_reference_inverse (P:CutWaveletData T)(x:CoeffSpace (d+1)):
    actualPhysicalN P x=(physicalReferenceSynthesis A T).symm (physicalCutOperator A P x):=by
  change (chartBasis T).repr (actualNilpotentChart P ((chartBasis T).repr.symm x))=
    (chartBasis T).repr ((physicalTileL2Equiv T) ((actualFourier _) ((actualFourier _).symm
      ((physicalTileL2Equiv T).symm (actualNilpotentChart P ((chartBasis T).repr.symm x))))))
  rw [(actualFourier _).apply_symm_apply,(physicalTileL2Equiv T).apply_symm_apply]

theorem physical_N_square_zero (P:CutWaveletData T)(x:CoeffSpace (d+1)):
    actualPhysicalN P (actualPhysicalN P x)=0:=by
  change (chartBasis T).repr (actualNilpotentChart P ((chartBasis T).repr.symm
    ((chartBasis T).repr (actualNilpotentChart P ((chartBasis T).repr.symm x)))))=0
  rw [(chartBasis T).repr.symm_apply_apply,actualNilpotentChart_square_zero,map_zero]

theorem physical_N_norm_exact (P:CutWaveletData T):‖actualPhysicalN P‖=‖actualNilpotentChart P‖:=by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖(chartBasis T).repr (actualNilpotentChart P ((chartBasis T).repr.symm x))‖≤_
    rw [(chartBasis T).repr.norm_map]
    exact ((actualNilpotentChart P).le_opNorm _).trans_eq (by rw [(chartBasis T).repr.symm.norm_map])
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have H:‖actualPhysicalN P ((chartBasis T).repr y)‖≤‖actualPhysicalN P‖*‖(chartBasis T).repr y‖:=
      (actualPhysicalN P).le_opNorm _
    change ‖(chartBasis T).repr (actualNilpotentChart P ((chartBasis T).repr.symm ((chartBasis T).repr y)))‖≤_ at H
    rw [(chartBasis T).repr.symm_apply_apply,(chartBasis T).repr.norm_map,(chartBasis T).repr.norm_map] at H
    exact H

/-- Literal spatial synthesis identity and bounded square-zero relative
synthesis, with the actual reference and edited generators, Prop 3.1. -/
theorem actual_physical_nilpotent_synthesis (hD:D.B=adjointAut A) (P:CutWaveletData T)(hMem:MemLp P.h 2 volume):
    let Sψ:=physicalReferenceSynthesis A T
    let Sh:=physicalCutOperator A P
    let N:=actualPhysicalN P
    (∀v:WaveIndex (d+1),Sψ (lp.single 2 v 1)=
      actualSpatialAffine A v.1 v.2 ((actualFourier _).symm (waveletReferenceL2 T))) ∧
    (∀v:WaveIndex (d+1),Sh (lp.single 2 v 1)=
      actualSpatialAffine A v.1 v.2 ((actualFourier _).symm (hMem.toLp P.h))) ∧
    (∀x,N x=Sψ.symm (Sh x))∧(∀x,N (N x)=0):=
  ⟨physical_reference_synthesis_atoms hD,physical_cut_operator_atoms hD P hMem,
    physical_N_is_reference_inverse P,physical_N_square_zero P⟩

/-- Prop 4.1 concrete coefficient relative operator beta, rather than
only the conjugate chart. -/
theorem actual_physical_N_annular_bound (P:CutWaveletData T){a b:ℝ}(ha:0<a)(hab:a≤b)
    (hK:∀x∈P.K,a≤D.star x∧D.star x≤b):
    ‖actualPhysicalN P‖≤P.M*Real.sqrt ((frequencyCoverCount P:ℝ)*(annularCount D a b:ℝ)):=by
  rw [physical_N_norm_exact]
  exact actualNilpotentChart_real_bound P ha hab hK
/-- Literal spatial reference-plus-cut synthesis and its optimal
squared bounds. The Fourier transform and both chart maps are unitary,
so no norm loss from the physical realization. -/
def physicalCutSynthesis (P:CutWaveletData T)(δ:ℝ)(hδ:0<δ):
    CoeffSpace (d+1)≃L[ℂ]FreqL2 (d+1):=
  (actualCutSynthesis P δ hδ).trans (actualFourier _).symm.toContinuousLinearEquiv
lemma physical_cut_synthesis_atoms (hD:D.B=adjointAut A) (P:CutWaveletData T)(hMem:MemLp P.h 2 volume){δ:ℝ}(hδ:0<δ)
    (v:WaveIndex (d+1)):
    physicalCutSynthesis P δ hδ (lp.single 2 v 1)=
      actualSpatialAffine A v.1 v.2 ((actualFourier _).symm (hMem.toLp P.h+(δ:ℂ)•waveletReferenceL2 T)):=by
  apply (actualFourier (d+1)).injective
  rw [actual_L2_affine_fourier_covariance,(actualFourier _).apply_symm_apply,←hD]
  change (actualFourier (d+1)) ((actualFourier _).symm (actualCutSynthesis P δ hδ (lp.single 2 v 1)))=_
  rw [(actualFourier _).apply_symm_apply,actual_cut_synthesis_atoms P hMem hδ]
theorem actual_physical_synthesis_exact_bounds (P:CutWaveletData T){δ:ℝ}(hδ:0<δ):
    let U:=physicalCutSynthesis P δ hδ
    let β:=‖actualPhysicalN P‖
    (∀x,(shearLower β δ)^2*‖x‖^2≤‖U x‖^2∧‖U x‖^2≤(shearUpper β δ)^2*‖x‖^2)∧
    (∀L:ℝ,(∀x,L*‖x‖^2≤‖U x‖^2)→L≤(shearLower β δ)^2)∧
    (∀B:ℝ,(∀x,‖U x‖^2≤B*‖x‖^2)→(shearUpper β δ)^2≤B):=by
  dsimp only
  have he:∀x:CoeffSpace (d+1),‖physicalCutSynthesis P δ hδ x‖=‖actualCutSynthesis P δ hδ x‖:=by
    intro x
    change ‖(actualFourier _).symm (actualCutSynthesis P δ hδ x)‖=_
    exact (actualFourier _).symm.norm_map _
  simpa only [physical_N_norm_exact,he] using actual_cut_synthesis_sharp P hδ
end
end R157
