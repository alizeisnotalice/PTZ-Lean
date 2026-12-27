import Caloric.ActualJWCapacityNull
import Caloric.ActualPlanarComplexTransport

/-! The actual planar finite-pole capacity-null theorem transported
to the honest complex coordinate. Every positive-capacity compact
in the preimage would give a finite-energy probability on its
actual isometric image, contradicting the complex zero capacity.
No asserted invariant capacity lemma is needed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jwLogCapacity_empty {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]:
    jwLogCapacity (∅:Set X)=0:=by
  have h: {e:ℝ≥0∞|∃μ:Measure X,IsProbabilityMeasure μ∧μ (∅:Set X)ᶜ=0∧e=jwLogEnergy μ}=∅:=by
    ext e
    constructor
    · rintro ⟨μ,hProb,hMu,_⟩
      letI:=hProb
      rw [compl_empty,measure_univ] at hMu
      exact (one_ne_zero hMu).elim
    · simp
  unfold jwLogCapacity jwLogMinEnergy
  rw [h]
  simp

theorem jw_isometry_compact_capacity_pullback_zero
    {X Y:Type*}[MetricSpace X][MetricSpace Y]
    [MeasurableSpace X][MeasurableSpace Y][BorelSpace X][BorelSpace Y]
    [SecondCountableTopology X][SecondCountableTopology Y]
    {f:X→Y}(hF:Isometry f){K:Set X}(hK:IsCompact K)
    (hCap:jwLogCapacity (f '' K)=0):jwLogCapacity K=0:=by
  by_cases hE:K.Nonempty
  · by_contra hNZ
    have hNN:0≤jwLogCapacity K:=by unfold jwLogCapacity;split <;> positivity
    have hP:0<jwLogCapacity K:=lt_of_le_of_ne hNN (Ne.symm hNZ)
    obtain ⟨μ,hProb,hμ,hMin,hFin⟩:=jw_compact_energy_minimizer_finite K hK hE hP
    letI:=hProb
    let ν:=Measure.map f μ
    letI:IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff
      hF.continuous.measurable.aemeasurable).mpr hProb
    have hν:ν (f '' K)ᶜ=0:=by
      unfold ν
      rw [Measure.map_apply hF.continuous.measurable (hK.image hF.continuous).measurableSet.compl,
        preimage_compl,Set.preimage_image_eq _ hF.injective]
      exact hμ
    have hFν:jwLogEnergy ν≠∞:=by
      unfold ν
      rwa [jwLogEnergy_map_isometry μ hF]
    exact (ne_of_gt (jwLogCapacity_pos_of_finite_energy ν hν hFν)) hCap
  · rw [Set.not_nonempty_iff_eq_empty.mp hE,jwLogCapacity_empty]

theorem jw_complex_harmonic_Borel_capacity_null {D E:Set ℂ}
    (hD:IsOpen D)(hDb:Bornology.IsBounded D)
    (hE:MeasurableSet E)(hED:E⊆Dᶜ)
    (hCap:∀K⊆E,IsCompact K→jwLogCapacity K=0){z:ℂ}(hz:z∈D):
    complexBrownianMeasure D z E=0:=by
  let D':=diskCoordinate ⁻¹' D
  let E':=diskCoordinate ⁻¹' E
  have hD':IsOpen D':=hD.preimage diskCoordinate.continuous
  have hDb':Bornology.IsBounded D':=complexChart_bounded hDb
  have hE':MeasurableSet E':=hE.preimage diskCoordinate.continuous.measurable
  have hED':E'⊆D'ᶜ:=fun w hw=>hED hw
  have hz':diskCoordinate.symm z∈D':=by simpa [D'] using hz
  have hCap':∀A⊆E',IsCompact A→jwLogCapacity A=0:=by
    intro A hA hAc
    have hh:diskCoordinate '' A⊆E:=fun x hx=>by
      obtain ⟨a,ha,rfl⟩:=hx
      exact hA ha
    exact jw_isometry_compact_capacity_pullback_zero diskCoordinate.isometry hAc
      (hCap (diskCoordinate '' A) hh (hAc.image diskCoordinate.continuous))
  have h:=jw_actual_harmonic_Borel_capacity_null hD' hDb' hE' hED' hCap' hz'
  unfold complexBrownianMeasure
  rw [Measure.map_apply diskCoordinate.continuous.measurable hE]
  exact h

end Caloric.Actual
