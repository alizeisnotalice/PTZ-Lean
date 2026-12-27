import Caloric.ActualJWUnitDiskAbsorptionData
import Caloric.ActualJWComplexCapacityNull
import Caloric.ActualPlanarHarmonicExit

/-! True unit-disk removed-compact absorption probability with the
original finite-pole harmonic measure, via actual bounded harmonic
exit representation and the actual capacity-null exceptional set.
Exact quantitative errors: midpoint 6τ, boundary 2τ². No assumption
that the removed compact is a disk, smooth, or regular. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jw_unitBadBoundary_capacity_null (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    {z:ℂ}(hz:z∈jwUnitKilledDomain K):
    complexBrownianMeasure (jwUnitKilledDomain K) z (jwUnitBadBoundary μ K)=0:=by
  have hD:=jw_unitKilledDomain_open hK
  have hDB:=jw_unitKilledDomain_bounded K
  have hE:=jw_unitBadBoundary_measurable μ hK.measurableSet
  have hED:jwUnitBadBoundary μ K⊆(jwUnitKilledDomain K)ᶜ:=by
    intro x hx h
    exact h.2 hx.1
  have hDiam:∀x∈K,∀a∈K,‖x-a‖≤1:=by
    intro x hx a ha
    linarith [norm_sub_le x a,hB x hx,hB a ha]
  have hCap:∀A⊆jwUnitBadBoundary μ K,IsCompact A→jwLogCapacity A=0:=by
    intro A hA hAc
    by_cases hN:A.Nonempty
    · exact jw_equilibrium_nonEquality_compact_capacity_zero hK μ hμ hMin hFin hDiam hAc hN hA
    · rw [Set.not_nonempty_iff_eq_empty.mp hN,jwLogCapacity_empty]
  exact jw_complex_harmonic_Borel_capacity_null hD hDB hE hED hCap hz

theorem jw_unitPotential_actual_exit_representation (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    {z:ℂ}(hz:z∈jwUnitKilledDomain K):
    jwUnitPotential μ K z=
      ∫e,jwUnitBoundaryCharge μ K e∂complexBrownianMeasure (jwUnitKilledDomain K) z:=by
  let D:=jwUnitKilledDomain K
  let ω:=complexBrownianMeasure D z
  have hD:=jw_unitKilledDomain_open hK
  have hDB:=jw_unitKilledDomain_bounded K
  let C:ℝ:=(jwLogEnergy μ).toReal+2*τ
  have hC:0≤C:=by unfold C;positivity
  have hH:HarmonicOnNhd (jwUnitPotential μ K) D:=by
    intro w hw
    have hN:‖w‖<1:=by simpa [dist_zero_right] using mem_ball.mp hw.1
    exact jw_unitPotential_harmonicAt μ hK hτ hτU hB hN.le hw.2
  have hBound:∀w∈D,‖jwUnitPotential μ K w‖≤C:=by
    intro w hw
    have hN:‖w‖<1:=by simpa [dist_zero_right] using mem_ball.mp hw.1
    obtain ⟨hL,hU⟩:=jw_unitPotential_nonnegative_bounded μ hK hμ hMin hFin hτ hτU hB hN hw.2
    rw [Real.norm_eq_abs,abs_of_nonneg hL]
    exact hU
  have hFront:ω (frontier D)ᶜ=0:=jwComplexExit_frontier_full hD hz
  have hBad:ω (jwUnitBadBoundary μ K)=0:=
    jw_unitBadBoundary_capacity_null μ hK hμ hMin hFin hτ hτU hB hz
  have hGood:∀ᵐe∂ω,e∉jwUnitBadBoundary μ K:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hBad
  have hFr:∀ᵐe∂ω,e∈frontier D:=ae_iff.mpr hFront
  have hLim:∀ᵐe∂ω,Tendsto (jwUnitPotential μ K) (𝓝[D] e)
      (𝓝 (jwUnitBoundaryCharge μ K e)):=by
    filter_upwards [hFr,hGood] with e he hg
    exact jw_unitBoundaryCharge_limit μ hK hμ hMin hFin hτ hτU hB he hg
  exact actual_complex_harmonic_exit_integral hD hDB hH hC hBound hz
    (jwUnitBoundaryCharge μ K) (jw_unitBoundaryCharge_measurable μ hK.measurableSet) hLim

/-- Actual finite-pole hit probability of the compact removed from
the unit disk, no assumed probability or approximation. -/
def jwUnitAbsorption (K:Set ℂ)(z:ℂ):ℝ:=
  (complexBrownianMeasure (jwUnitKilledDomain K) z K).toReal

theorem jw_unitAbsorption_midpoint_bounds (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    (hγ:2*τ^2<(jwLogEnergy μ).toReal)
    {z:ℂ}(hz:‖z‖=1/2):
    (Real.log 2-6*τ)/((jwLogEnergy μ).toReal+2*τ^2)≤jwUnitAbsorption K z ∧
      jwUnitAbsorption K z≤(Real.log 2+6*τ)/((jwLogEnergy μ).toReal-2*τ^2):=by
  let γ:ℝ:=(jwLogEnergy μ).toReal
  let D:=jwUnitKilledDomain K
  have hzD:z∈D:=by
    refine ⟨mem_ball.mpr (by rw [dist_zero_right,hz];norm_num),?_⟩
    intro h;linarith [hB z h]
  let ω:=complexBrownianMeasure D z
  have hD:=jw_unitKilledDomain_open hK
  letI:IsFiniteMeasure (harmonicMeasure (diskCoordinate ⁻¹' D) (diskCoordinate.symm z)):=
    harmonicMeasure_finite (hD.preimage diskCoordinate.continuous) _
  haveI:IsFiniteMeasure ω:=by
    unfold ω complexBrownianMeasure
    infer_instance
  have hEq:=jw_unitPotential_actual_exit_representation μ hK hμ hMin hFin hτ hτU hB hzD
  obtain ⟨hL,hU⟩:=jw_unitBoundaryCharge_integral_squeeze μ hK hμ hτ hτU hB ω
  change (γ-2*τ^2)*jwUnitAbsorption K z≤_ at hL
  change _≤(γ+2*τ^2)*jwUnitAbsorption K z at hU
  rw [←hEq] at hL hU
  obtain ⟨hM1,hM2⟩:=abs_le.mp (jw_unitPotential_midpoint_error μ hK hμ hτ hτU hB hz)
  have hA:0<γ+2*τ^2:=by
    change 2*τ^2<γ at hγ
    nlinarith
  have hC:0<γ-2*τ^2:=sub_pos.mpr hγ
  constructor
  · apply (div_le_iff₀ hA).2
    rw [mul_comm]
    linarith
  · apply (le_div_iff₀ hC).2
    rw [mul_comm]
    linarith

end Caloric.Actual
