import Caloric.ActualJWFirstVariation
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The actual equilibrium potential equals the minimum energy almost
everywhere for the equilibrium probability; every compact strict
sublevel subset of K has zero logarithmic capacity. This is the
energy-side Frostman conclusion, derived from the true first
variation against supported finite-energy probabilities rather than
assuming a harmonic/Green representation. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

theorem jwMixedEnergy_mono {μ ν ρ σ:Measure X}
    (hμ:μ≤ρ)(hν:ν≤σ):jwMixedEnergy μ ν≤jwMixedEnergy ρ σ := by
  unfold jwMixedEnergy
  exact lintegral_mono' hμ (fun x=>lintegral_mono' hν (fun _=>le_rfl))

theorem jwLogEnergy_scaled (μ:Measure X) [IsFiniteMeasure μ]
    (a:ℝ≥0∞) (ha:a≠∞) :
    jwLogEnergy (a•μ)=a^2*jwLogEnergy μ := by
  change jwMixedEnergy (a•μ) (a•μ)=a^2*jwMixedEnergy μ μ
  rw [jwMixedEnergy_smul_left,jwMixedEnergy_smul_right]
  ring

theorem jw_mixed_lt_constant {μ ν:Measure X} [IsProbabilityMeasure ν]
    {c:ℝ≥0∞}(hc:c≠∞)
    (h:∀ᵐ x∂ν,jwLogPotential μ x<c) :
    jwMixedEnergy ν μ<c := by
  have hF:jwMixedEnergy ν μ≠∞ := ne_top_of_le_ne_top hc (by
    unfold jwMixedEnergy
    calc
      _≤∫⁻ x,c ∂ν:=lintegral_mono_ae (h.mono fun _ hx=>hx.le)
      _=c:=by simp)
  unfold jwMixedEnergy
  have H:=lintegral_strict_mono (μ:=ν)
    (IsProbabilityMeasure.ne_zero ν)
    (aemeasurable_const (μ:=ν)) hF h
  simpa using H

theorem jw_equilibrium_potential_ge_ae {K:Set X} (μ:Measure X)
    [IsProbabilityMeasure μ] (hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K) (hFin:jwLogEnergy μ≠∞):
    ∀ᵐ x∂μ,jwLogEnergy μ≤jwLogPotential μ x := by
  let v:=jwLogEnergy μ
  let A:Set X:={x|jwLogPotential μ x<v}
  have hA:MeasurableSet A:=measurableSet_lt (jwLogPotential_measurable μ) measurable_const
  have hNull:μ A=0:=by
    by_contra hpos
    let c:ℝ≥0∞:=(μ A)⁻¹
    let ν:Measure X:=c•μ.restrict A
    have hc:c≠∞:=ENNReal.inv_ne_top.mpr hpos
    have hν:IsProbabilityMeasure ν:=⟨by
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)⟩
    letI:IsProbabilityMeasure ν:=hν
    have hDom:ν≤c•μ:=by
      apply Measure.le_iff.mpr
      intro S hS
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      gcongr
      exact Measure.restrict_le_self
    have hνK:ν Kᶜ=0:=by
      apply le_antisymm _ zero_le
      have H : (c•μ) Kᶜ=0:=by rw [Measure.smul_apply,smul_eq_mul,hμ,mul_zero]
      exact (hDom Kᶜ).trans_eq H
    have hνF:jwLogEnergy ν≠∞:=ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hc) hFin)
      ((jwMixedEnergy_mono hDom hDom).trans_eq (jwLogEnergy_scaled μ c hc))
    have hνA:∀ᵐ x∂ν,x∈A:=by
      apply ae_iff.mpr
      change ν Aᶜ=0
      rw [show ν=c•μ.restrict A from rfl,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA.compl]
      simp
    have hlt:=jw_mixed_lt_constant (μ:=μ) (ν:=ν) hFin
      (hνA.mono fun _ hx=>hx)
    exact hlt.not_ge (jw_equilibrium_mixed_ge μ ν hμ hνK hMin hFin hνF)
  exact ae_iff.mpr (by simpa [A,v,not_le] using hNull)

theorem jw_equilibrium_potential_eq_ae {K:Set X} (μ:Measure X)
    [IsProbabilityMeasure μ] (hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K) (hFin:jwLogEnergy μ≠∞):
    jwLogPotential μ=ᵐ[μ](fun _=>jwLogEnergy μ) := by
  have hge:=jw_equilibrium_potential_ge_ae μ hμ hMin hFin
  symm
  apply ae_eq_of_ae_le_of_lintegral_le hge
  · simpa using hFin
  · exact (jwLogPotential_measurable μ).aemeasurable
  · simp [jwLogEnergy,jwLogPotential]

/-- Every compact subset of a strict equilibrium-potential sublevel
has zero true normalized logarithmic capacity. This proves a concrete
compact polar-set assertion, not a claim of analytic harmonic
regularity. -/
theorem jw_equilibrium_compact_sublevel_capacity_zero {K A:Set X}
    (μ:Measure X) [IsProbabilityMeasure μ] (hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K) (hFin:jwLogEnergy μ≠∞)
    (hA:IsCompact A)(hNe:A.Nonempty)(hSub:A⊆K)
    (hStrict:∀x∈A,jwLogPotential μ x<jwLogEnergy μ) :
    jwLogCapacity A=0:=by
  have hCapNonneg:0≤jwLogCapacity A:=by unfold jwLogCapacity;split <;> positivity
  by_contra hNZ
  have hCap:0<jwLogCapacity A:=lt_of_le_of_ne hCapNonneg (fun h=>hNZ h.symm)
  obtain ⟨ν,hν,hνA,hMinA,hνF⟩:=jw_compact_energy_minimizer_finite A hA hNe hCap
  letI:IsProbabilityMeasure ν:=hν
  have hνK:ν Kᶜ=0:=measure_mono_null (compl_subset_compl.mpr hSub) hνA
  have hAE:∀ᵐ x∂ν,jwLogPotential μ x<jwLogEnergy μ:=
    (ae_iff.mpr hνA : ∀ᵐ x∂ν,x∈A).mono (fun x hx=>hStrict x hx)
  have hlt:=jw_mixed_lt_constant (μ:=μ) (ν:=ν) hFin hAE
  exact hlt.not_ge (jw_equilibrium_mixed_ge μ ν hμ hνK hMin hFin hνF)

#print axioms jw_equilibrium_potential_ge_ae
#print axioms jw_equilibrium_potential_eq_ae
#print axioms jw_equilibrium_compact_sublevel_capacity_zero
end Caloric.Actual
