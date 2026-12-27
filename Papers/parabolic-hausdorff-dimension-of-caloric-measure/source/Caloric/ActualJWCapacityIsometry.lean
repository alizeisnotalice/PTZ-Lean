import Caloric.ActualJWEquilibrium
import Caloric.ActualHarmonicDisk
/-! Classical compact minimum logarithmic energy is unchanged by an
actual surjective isometry. The true Euclidean-plane/complex chart
therefore preserves capacity and the minimizing Robin constant.
Source-only. -/
noncomputable section
open scoped ENNReal Classical
namespace Caloric.Actual
open Set MeasureTheory

theorem jwLogMinEnergy_isometry_homeomorph
    {X Y:Type*}[MetricSpace X][MetricSpace Y]
    [MeasurableSpace X][MeasurableSpace Y][BorelSpace X][BorelSpace Y]
    [SecondCountableTopology X][SecondCountableTopology Y]
    (e:X≃ₜ Y)(he:Isometry e)(hes:Isometry e.symm)
    {K:Set X}(hK:IsCompact K)(hNe:K.Nonempty):
    jwLogMinEnergy (e '' K)=jwLogMinEnergy K:=by
  let A:=e '' K
  have hA:IsCompact A:=hK.image e.continuous
  have hAN:A.Nonempty:=hNe.image e
  obtain ⟨μ,hμP,hμS,hμMin⟩:=jw_compact_energy_minimizer K hK hNe
  letI:=hμP
  let ν:=Measure.map e μ
  have hνP:IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff
    e.continuous.measurable.aemeasurable).mpr hμP
  have hνS:ν Aᶜ=0:=by
    unfold ν
    rw [Measure.map_apply e.continuous.measurable hA.measurableSet.compl,
      preimage_compl,show e ⁻¹' A=K from Set.preimage_image_eq _ e.injective]
    exact hμS
  have hνE:jwLogEnergy ν=jwLogMinEnergy K:=by
    rw [show ν=Measure.map e μ from rfl,jwLogEnergy_map_isometry μ he,hμMin]
  obtain ⟨η,hηP,hηS,hηMin⟩:=jw_compact_energy_minimizer A hA hAN
  letI:=hηP
  let ρ:=Measure.map e.symm η
  have hρP:IsProbabilityMeasure ρ:=(Measure.isProbabilityMeasure_map_iff
    e.symm.continuous.measurable.aemeasurable).mpr hηP
  have hρS:ρ Kᶜ=0:=by
    rw [show ρ=Measure.map e.symm η from rfl,
      Measure.map_apply e.symm.continuous.measurable hK.measurableSet.compl,preimage_compl]
    have hh:e.symm ⁻¹' K=A:=by
      ext x
      constructor
      · intro hx; exact ⟨e.symm x,hx,e.apply_symm_apply x⟩
      · rintro ⟨x,hx,rfl⟩; simpa using hx
    rwa [hh]
  have hρE:jwLogEnergy ρ=jwLogMinEnergy A:=by
    rw [show ρ=Measure.map e.symm η from rfl,jwLogEnergy_map_isometry η hes,hηMin]
  change jwLogMinEnergy A=jwLogMinEnergy K
  apply le_antisymm
  · rw [←hνE]; exact sInf_le ⟨ν,hνP,hνS,rfl⟩
  · rw [←hρE]; exact sInf_le ⟨ρ,hρP,hρS,rfl⟩

theorem jwLogMinEnergy_diskCoordinate {K:Set (Spatial 2)}
    (hK:IsCompact K)(hNe:K.Nonempty):
    jwLogMinEnergy (diskCoordinate '' K)=jwLogMinEnergy K:=
  jwLogMinEnergy_isometry_homeomorph diskCoordinate.toHomeomorph
    diskCoordinate.isometry diskCoordinate.symm.isometry hK hNe

theorem jwLogCapacity_diskCoordinate {K:Set (Spatial 2)}
    (hK:IsCompact K)(hNe:K.Nonempty):
    jwLogCapacity (diskCoordinate '' K)=jwLogCapacity K:=by
  unfold jwLogCapacity
  rw [jwLogMinEnergy_diskCoordinate hK hNe]

theorem jw_minEnergy_real_eq_neglog_capacity
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {K:Set X}(hC:0<jwLogCapacity K):
    (jwLogMinEnergy K).toReal= -Real.log (jwLogCapacity K):=by
  unfold jwLogCapacity at hC ⊢
  have hFin:jwLogMinEnergy K≠∞:=by
    intro h
    simp [h] at hC
  rw [if_neg hFin,Real.log_exp,neg_neg]

#print axioms jwLogMinEnergy_isometry_homeomorph
#print axioms jwLogCapacity_diskCoordinate
#print axioms jw_minEnergy_real_eq_neglog_capacity
end Caloric.Actual
