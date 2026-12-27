import Caloric.ActualJWInfinityCompetitor

/-! Actual infinity-chart harmonic measure is a logarithmic-energy
minimizer on a diameter-one compact carrier with a bounded inversion
chart. This is not a definition of harmonic measure by energy:
the chart law is the independently constructed Brownian exit and
the proof uses its independently verified analytic Perron resolutivity.

No uniqueness of minimizers or a q.e. boundary-limit theorem is assumed.
The negative harmonic point-minus-equilibrium potential is the actual
upper-Perron comparison function for the negated clipped continuous
data. Then all true monotone log truncations give the energy minimum. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jw_infinity_point_upperClass (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {y:ℂ}(hy:y∈K)(hDiam:∀a∈K,dist y a≤1)(m:ℕ):
    complexUpperClass (jwInfinityChart K)
      (fun e=> -jwInfinityClippedDatum (jwLogEnergy μ).toReal y m e⁻¹)
      (fun w=>((-jwInfinityPointPotential μ K y w:ℝ):EReal)):=by
  let D:=jwInfinityChart K
  let H:=jwInfinityPointPotential μ K y
  let v (w:ℂ):EReal:=((-H w:ℝ):EReal)
  let f:=jwInfinityClippedDatum (jwLogEnergy μ).toReal y m
  have hH:HarmonicOnNhd H D:=jw_infinity_point_harmonic_chart μ hK hμ hy
  have hCont:ContinuousOn (fun w=> -H w) D:=hH.continuousOn.neg
  have hV:ContinuousOn v D:=continuous_coe_real_ereal.comp_continuousOn hCont
  refine ⟨hV.lowerSemicontinuousOn,?_,?_,?_⟩
  · intro c r hr hSub g hg hgH hgB x hx
    have hSubB:ball c r⊆D:=fun z hz=>hSub (ball_subset_closedBall hz)
    have hNegH:HarmonicOnNhd (fun w=> -H w) (ball c r):=(hH.neg).mono hSubB
    have hNegC:ContinuousOn (fun w=> -H w) (closedBall c r):=hCont.mono hSub
    have hb:∀z∈sphere c r,g z≤ -H z:=fun z hz=>EReal.coe_le_coe_iff.mp (hgB z hz)
    exact EReal.coe_le_coe_iff.mpr (jw_harmonic_disk_comparison hr hg hNegC hgH hNegH hb hx)
  · obtain ⟨B,hB⟩:=jw_infinity_point_upper_bound μ hK hμ hMin hFin hy
    exact ⟨-B,fun w hw=>EReal.coe_le_coe_iff.mpr (neg_le_neg (hB w hw))⟩
  · intro e he ε hε
    filter_upwards [jw_infinity_point_boundary_cap μ hK hμ hMin hFin hy hDiam m he hε]
      with w hw
    apply EReal.coe_le_coe_iff.mpr
    change - f e⁻¹-ε≤ -H w
    change H w≤ f e⁻¹+ε at hw
    linarith

theorem jw_infinity_clipped_log_integral_lower (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (hB:Bornology.IsBounded (jwInfinityChart K))
    {y:ℂ}(hy:y∈K)(hDiam:∀a∈K,dist y a≤1)(m:ℕ):
    -(jwLogEnergy μ).toReal≤∫z,jwClippedLogBCF y m z∂jwInfinityChartLaw K:=by
  let D:=jwInfinityChart K
  let γ:ℝ:=(jwLogEnergy μ).toReal
  let f:=jwInfinityClippedDatum γ y m
  let v (w:ℂ):EReal:=((-jwInfinityPointPotential μ K y w:ℝ):EReal)
  have hO:IsOpen D:=jwInfinityChart_open_compact hK
  haveI:IsProbabilityMeasure (jwInfinityChartLaw K):=
    jwInfinityChartLaw_probability hO hB
  have hClass:complexUpperClass D (fun e=> -f e⁻¹) v:=
    jw_infinity_point_upperClass μ hK hμ hMin hFin hy hDiam m
  have hU:complexPerronUpper D (fun e=> -f e⁻¹) 0≤v 0:=by
    unfold complexPerronUpper
    exact sInf_le ⟨v,hClass,rfl⟩
  have hv:v 0=0:=by simp [v,jwInfinityPointPotential]
  rw [hv] at hU
  have hLower:0≤jwInfinityPerronLower K f:=by
    unfold jwInfinityPerronLower complexPerronLower
    exact EReal.neg_nonneg.mpr hU
  have hRes: jwInfinityPerronLower K f=
      ((∫z,f z∂jwInfinityChartLaw K:ℝ):EReal):=(jwInfinityPWB_resolutive hO hB f).2
  rw [hRes] at hLower
  have hReal:0≤∫z,f z∂jwInfinityChartLaw K:=EReal.coe_nonneg.mp hLower
  have hEq:(∫z,f z∂jwInfinityChartLaw K)=γ+
      ∫z,jwClippedLogBCF y m z∂jwInfinityChartLaw K:=by
    change (∫z,γ+jwClippedLogBCF y m z∂jwInfinityChartLaw K)=_
    rw [integral_add (integrable_const _)
      ((jwClippedLogBCF y m).integrable (μ:=jwInfinityChartLaw K)),integral_const]
    simp
  rw [hEq] at hReal
  unfold γ at hReal
  linarith

/-- Literal actual harmonic measure at infinity minimizes the true
logarithmic energy. This holds for every bounded infinity chart
of a compact of diameter at most one and strictly positive capacity.
The normalization and support are the actual Brownian image measure. -/
theorem jw_actual_infinity_harmonic_equilibrium {K:Set ℂ}(hK:IsCompact K)
    (hKn:K.Nonempty)(hCap:0<jwLogCapacity K)
    (hB:Bornology.IsBounded (jwInfinityChart K))
    (hDiam:∀y∈K,∀a∈K,dist y a≤1):
    IsProbabilityMeasure (jwInfinityChartLaw K) ∧
    jwInfinityChartLaw K Kᶜ=0 ∧
    jwLogEnergy (jwInfinityChartLaw K)=jwLogMinEnergy K ∧
    jwLogEnergy (jwInfinityChartLaw K)≠∞:=by
  obtain ⟨μ,hProb,hμ,hMin,hFin⟩:=jw_compact_energy_minimizer_finite K hK hKn hCap
  letI:=hProb
  have hO:IsOpen (jwInfinityChart K):=jwInfinityChart_open_compact hK
  let hP:=jwInfinityChartLaw_probability hO hB
  letI:=hP
  have hSupp:=jwInfinityChartLaw_supported hO
  have hMinF:jwLogMinEnergy K≠∞:=by rwa [←hMin]
  have hLower:∀y∈K,∀m:ℕ,-(jwLogMinEnergy K).toReal≤
      ∫z,jwClippedLogBCF y m z∂jwInfinityChartLaw K:=by
    intro y hy m
    rw [←hMin]
    exact jw_infinity_clipped_log_integral_lower μ hK hμ hMin hFin hB hy (hDiam y hy) m
  have hExact:=jw_energy_minimizer_of_clipped_lower (jwInfinityChartLaw K) hSupp hDiam hMinF hLower
  exact ⟨hP,hSupp,hExact,by rwa [hExact]⟩

end Caloric.Actual
