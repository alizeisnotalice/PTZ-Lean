import Caloric.ActualJWKernelWeak

/-! Actual equilibrium probability attaining the normalized truncated
logarithmic-energy infimum on every nonempty compact set. For diameter
at most one the kernel is the classical logarithmic kernel. The
proof uses compactness of probability measures on the genuine compact
subtype and the true weak lower-semicontinuity proved in the preceding
module. No Green-function/equilibrium identification, uniqueness or
Frostman equilibrium-potential theorem is assumed.
Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric

section Push
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]

theorem jwLogKernel_isometry {f:X→Y}(h:Isometry f)(x y:X) :
    jwLogKernel (f x) (f y)=jwLogKernel x y := by
  by_cases hxy:x=y
  · subst y
    simp [jwLogKernel]
  · have hne:f x≠f y:=fun h'=>hxy (h.injective h')
    simp [jwLogKernel,hxy,hne,h.dist_eq]

theorem jwLogEnergy_map_isometry (μ:Measure X) [IsFiniteMeasure μ]
    {f:X→Y}(h:Isometry f) :
    jwLogEnergy (Measure.map f μ)=jwLogEnergy μ := by
  rw [jwLogEnergy_prod,jwLogEnergy_prod,
    Measure.map_prod_map _ _ h.continuous.measurable h.continuous.measurable,
    lintegral_map jwLogKernel_joint_measurable (h.continuous.measurable.prodMap h.continuous.measurable)]
  apply lintegral_congr_ae
  filter_upwards [] with z
  exact jwLogKernel_isometry h z.1 z.2

end Push

section Compact
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

theorem jw_compact_energy_minimizer (K:Set X) (hK:IsCompact K) (hNe:K.Nonempty) :
    ∃μ:Measure X,IsProbabilityMeasure μ ∧ μ Kᶜ=0 ∧
      jwLogEnergy μ=jwLogMinEnergy K := by
  haveI : CompactSpace K:=isCompact_iff_compactSpace.mp hK
  obtain ⟨x,hx⟩:=hNe
  let ν : ProbabilityMeasure K:=⟨Measure.dirac ⟨x,hx⟩,inferInstance⟩
  let E (p:ProbabilityMeasure K):ℝ≥0∞:=jwLogEnergy (p:Measure K)
  have hE:LowerSemicontinuous E:=jwLogEnergy_probability_lsc
  obtain ⟨p,hp,hMin⟩:=LowerSemicontinuousOn.exists_isMinOn
    (show (univ:Set (ProbabilityMeasure K)).Nonempty from ⟨ν,mem_univ _⟩)
    isCompact_univ (hE.lowerSemicontinuousOn univ)
  let μ:Measure X:=Measure.map Subtype.val (p:Measure K)
  have hVal : Measurable (Subtype.val : K→X):=measurable_subtype_coe
  have hμ:IsProbabilityMeasure μ:=(Measure.isProbabilityMeasure_map_iff hVal.aemeasurable).mpr inferInstance
  have hNull : μ Kᶜ=0 := by
    rw [Measure.map_apply hVal hK.isClosed.measurableSet.compl]
    have he : (Subtype.val : K→X)⁻¹' Kᶜ=∅:=by ext z;simp
    rw [he,measure_empty]
  have hIso : Isometry (Subtype.val : K→X):=isometry_subtype_coe
  have hEnergy : jwLogEnergy μ=E p:=jwLogEnergy_map_isometry _ hIso
  refine ⟨μ,hμ,hNull,le_antisymm ?_ (sInf_le ⟨μ,hμ,hNull,rfl⟩)⟩
  apply le_sInf
  rintro v ⟨ρ,hρ,hρK,rfl⟩
  letI:IsProbabilityMeasure ρ:=hρ
  let qρ:Measure K:=Measure.comap Subtype.val ρ
  have hMap : Measure.map Subtype.val qρ=ρ := by
    rw [map_comap_subtype_coe hK.isClosed.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρK)
  have hq:IsProbabilityMeasure qρ:=by
    constructor
    have hMapU:=congrArg (fun m:Measure X=>m univ) hMap
    simpa [Measure.map_apply hVal MeasurableSet.univ] using hMapU
  let q : ProbabilityMeasure K:=⟨qρ,hq⟩
  letI:IsProbabilityMeasure qρ:=hq
  have hQEnergy : E q=jwLogEnergy ρ := by
    rw [←hMap,jwLogEnergy_map_isometry qρ hIso]
    rfl
  rw [hEnergy,←hQEnergy]
  exact hMin (mem_univ q)

theorem jw_compact_energy_minimizer_finite (K:Set X) (hK:IsCompact K)
    (hNe:K.Nonempty) (hCap:0<jwLogCapacity K) :
    ∃μ:Measure X,IsProbabilityMeasure μ ∧ μ Kᶜ=0 ∧
      jwLogEnergy μ=jwLogMinEnergy K ∧ jwLogEnergy μ≠∞ := by
  obtain ⟨μ,hμ,hNull,hmin⟩:=jw_compact_energy_minimizer K hK hNe
  have hF : jwLogMinEnergy K≠∞ := by
    intro h
    simp [jwLogCapacity,h] at hCap
  exact ⟨μ,hμ,hNull,hmin,by simpa [hmin] using hF⟩

end Compact
#print axioms jwLogEnergy_map_isometry
#print axioms jw_compact_energy_minimizer
#print axioms jw_compact_energy_minimizer_finite
end Caloric.Actual
