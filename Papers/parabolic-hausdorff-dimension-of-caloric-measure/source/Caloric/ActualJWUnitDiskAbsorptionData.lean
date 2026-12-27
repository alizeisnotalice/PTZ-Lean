import Caloric.ActualJWUnitDiskPotentialBounds
import Caloric.ActualJWInfinitySupport

/-! Boundary geometry and quantitative actual boundary-charge data
for the unit disk with compact K removed. Separates the purely
analytic and geometric facts from the stochastic boundary-limit
receiver, which is being proved independently from the actual
Brownian/Perron construction. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical ComplexConjugate
namespace Caloric.Actual
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

def jwUnitKilledDomain (K:Set ℂ):Set ℂ:=ball (0:ℂ) 1 \ K

def jwUnitBoundaryCharge (μ:Measure ℂ)(K:Set ℂ)(z:ℂ):ℝ:=
  K.indicator (fun w=>(jwLogEnergy μ).toReal+jwUnitLogCorrection μ K w) z

def jwUnitBadBoundary (μ:Measure ℂ)(K:Set ℂ):Set ℂ:=
  {z∈K|jwLogPotential μ z≠jwLogEnergy μ}

theorem jw_unitKilledDomain_open {K:Set ℂ}(hK:IsCompact K):
    IsOpen (jwUnitKilledDomain K):=isOpen_ball.sdiff hK.isClosed

theorem jw_unitKilledDomain_bounded (K:Set ℂ):
    Bornology.IsBounded (jwUnitKilledDomain K):=isBounded_ball.subset sdiff_subset

theorem jw_unitKilledDomain_frontier {K:Set ℂ}(hK:IsCompact K)
    {z:ℂ}(hz:z∈frontier (jwUnitKilledDomain K)):
    z∈K∨‖z‖=1:=by
  have hO:=jw_unitKilledDomain_open hK
  have hC:closure (jwUnitKilledDomain K)⊆closedBall (0:ℂ) 1:=by
    exact closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  rw [frontier,hO.interior_eq] at hz
  have hN:‖z‖≤1:=by simpa [dist_zero_right] using mem_closedBall.mp (hC hz.1)
  by_cases he:z∈K
  · exact Or.inl he
  · right
    apply le_antisymm hN
    by_contra! hh
    apply hz.2
    exact ⟨mem_ball.mpr (by simpa [dist_zero_right] using hh),he⟩

theorem jw_unitLogCorrection_measurable (μ:Measure ℂ)[IsFiniteMeasure μ](K:Set ℂ):
    Measurable (jwUnitLogCorrection μ K):=by
  have h:Measurable (fun p : ℂ × ℂ =>Real.log ‖1-conj p.2*p.1‖):=
    Real.measurable_log.comp (measurable_const.sub
      ((Complex.continuous_conj.measurable.comp measurable_snd).mul measurable_fst)).norm
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ.restrict K)).measurable

theorem jw_unitBoundaryCharge_measurable (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:MeasurableSet K):
    Measurable (jwUnitBoundaryCharge μ K):=
  ((jw_unitLogCorrection_measurable μ K).const_add _).indicator hK

theorem jw_unitBadBoundary_measurable (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:MeasurableSet K):
    MeasurableSet (jwUnitBadBoundary μ K):=hK.inter
      (measurableSet_eq_fun (jwLogPotential_measurable μ) measurable_const).compl

theorem jw_unitBoundaryCharge_limit (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    {z:ℂ}(hz:z∈frontier (jwUnitKilledDomain K))(hGood:z∉jwUnitBadBoundary μ K):
    Tendsto (jwUnitPotential μ K) (𝓝[jwUnitKilledDomain K] z) (𝓝 (jwUnitBoundaryCharge μ K z)):=by
  rcases jw_unitKilledDomain_frontier hK hz with hKz|hSphere
  · have hEq:jwLogPotential μ z=jwLogEnergy μ:=by
      by_contra he
      exact hGood ⟨hKz,he⟩
    have h:=jw_unitPotential_limit_on_goodK μ hK hμ hMin hFin hτ hτU hB hKz hEq
    have hSub:jwUnitKilledDomain K⊆Kᶜ:=fun _ h=>h.2
    simpa only [jwUnitBoundaryCharge,indicator_of_mem hKz] using
      h.mono_left (nhdsWithin_mono _ hSub)
  · have hNot:z∉K:=fun hc=>by linarith [hB z hc]
    have hC:ContinuousAt (jwUnitPotential μ K) z:=
      (jw_unitPotential_harmonicAt μ hK hτ hτU hB hSphere.le hNot).1.continuousAt
    have h:=hC.tendsto.mono_left (nhdsWithin_le_nhds (s:=jwUnitKilledDomain K))
    rw [jw_unitPotential_outer_zero μ hK hτ hτU hB hSphere] at h
    simpa [jwUnitBoundaryCharge,hNot] using h

theorem jw_unitBoundaryCharge_squeeze (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)(z:ℂ):
    K.indicator (fun _=>(jwLogEnergy μ).toReal-2*τ^2) z≤jwUnitBoundaryCharge μ K z ∧
    jwUnitBoundaryCharge μ K z≤K.indicator (fun _=>(jwLogEnergy μ).toReal+2*τ^2) z:=by
  by_cases hz:z∈K
  · have h:=abs_le.mp (jw_unitPotential_goodK_range μ hK hμ hτ hτU hB hz)
    simp only [jwUnitBoundaryCharge,indicator_of_mem hz]
    exact ⟨by linarith,by linarith⟩
  · simp [jwUnitBoundaryCharge,hz]

theorem jw_unitBoundaryCharge_integrable (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    (ω:Measure ℂ)[IsFiniteMeasure ω]:Integrable (jwUnitBoundaryCharge μ K) ω:=by
  apply Integrable.of_bound (jw_unitBoundaryCharge_measurable μ hK.measurableSet).aestronglyMeasurable
    ((jwLogEnergy μ).toReal+2*τ^2)
  refine ae_of_all _ fun z=>?_
  obtain ⟨hL,hU⟩:=jw_unitBoundaryCharge_squeeze μ hK hμ hτ hτU hB z
  rw [Real.norm_eq_abs]
  by_cases hz:z∈K
  · simp only [indicator_of_mem hz] at hL hU
    exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a:=jwLogEnergy μ)],hU⟩
  · simp only [jwUnitBoundaryCharge,indicator_of_notMem hz,abs_zero]
    positivity

theorem jw_unitBoundaryCharge_integral_squeeze (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    (ω:Measure ℂ)[IsFiniteMeasure ω]:
    ((jwLogEnergy μ).toReal-2*τ^2)*(ω K).toReal≤
      (∫z,jwUnitBoundaryCharge μ K z∂ω) ∧
    (∫z,jwUnitBoundaryCharge μ K z∂ω)≤
      ((jwLogEnergy μ).toReal+2*τ^2)*(ω K).toReal:=by
  have hI:=jw_unitBoundaryCharge_integrable μ hK hμ hτ hτU hB ω
  have hLo:Integrable (K.indicator (fun _=>(jwLogEnergy μ).toReal-2*τ^2)) ω:=
    (integrable_const _).indicator hK.measurableSet
  have hHi:Integrable (K.indicator (fun _=>(jwLogEnergy μ).toReal+2*τ^2)) ω:=
    (integrable_const _).indicator hK.measurableSet
  have hL:=integral_mono hLo hI (fun z=>(jw_unitBoundaryCharge_squeeze μ hK hμ hτ hτU hB z).1)
  have hU:=integral_mono hI hHi (fun z=>(jw_unitBoundaryCharge_squeeze μ hK hμ hτ hτU hB z).2)
  rw [integral_indicator hK.measurableSet,integral_const] at hL hU
  change ((ω.restrict K) univ).toReal*((jwLogEnergy μ).toReal-2*τ^2)≤_ at hL
  change _≤((ω.restrict K) univ).toReal*((jwLogEnergy μ).toReal+2*τ^2) at hU
  rw [Measure.restrict_apply_univ,mul_comm] at hL hU
  exact ⟨hL,hU⟩

end Caloric.Actual
