import Caloric.ActualJWAnnularHarmonic

/-! The actual equilibrium Green potential for a compact normalized
carrier containing a circular obstacle satisfies the annular
logarithmic comparison at EVERY interior point. Exceptional boundary
convergence is removed by the actual capacity-null exit theorem, not
assumed away. In particular all points of the circle have the
zero approached Green value. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jw_equilibrium_green_radius_bound (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (c:ℂ){S R:ℝ}(hS:0≤S)(hR:0<R)
    (hSupport:∀a∈K,‖a-c‖≤S){z:ℂ}(hz:z∉K)(hzR:‖z-c‖≤R):
    ‖jwExteriorPotential μ K z+(jwLogEnergy μ).toReal‖≤
      max 0 (Real.log (R+S)+(jwLogEnergy μ).toReal):=by
  have hn:=jw_equilibrium_green_nonnegative hK μ hμ hMin hFin z hz
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  have hInt:=jwExteriorLog_integrableOn μ hK hz
  have hUp:jwExteriorPotential μ K z≤Real.log (R+S):=by
    unfold jwExteriorPotential
    have hm:μ.restrict K=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
    calc
      _≤∫ _ in K,Real.log (R+S)∂μ:=by
        apply integral_mono_ae hInt (integrable_const _)
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hN:0<‖z-x‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun he=>hz (he.symm ▸ hx)))
        apply Real.log_le_log hN
        have hT:=norm_add_le (z-c) (c-x)
        rw [sub_add_sub_cancel,norm_sub_rev c x] at hT
        linarith [hSupport x hx]
      _=_:=by rw [hm,integral_const];simp
  have hUB:jwExteriorPotential μ K z+(jwLogEnergy μ).toReal≤
      Real.log (R+S)+(jwLogEnergy μ).toReal:=by linarith only [hUp]
  exact hUB.trans (le_max_right _ _)

theorem jw_equilibrium_annular_comparison (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈K,∀a∈K,‖x-a‖≤1)
    (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R)
    (hInner:sphere c r⊆K)(hFree:∀x,r<‖x-c‖→‖x-c‖≤R→x∉K)
    {a b:ℝ}(hab:a≤b)
    (hOuter:∀y∈sphere c R,a≤jwExteriorPotential μ K y+(jwLogEnergy μ).toReal ∧
      jwExteriorPotential μ K y+(jwLogEnergy μ).toReal≤b)
    {z:ℂ}(hz:z∈jwAnnulus c r R):
    a*jwAnnularProfile c r R z≤jwExteriorPotential μ K z+(jwLogEnergy μ).toReal ∧
      jwExteriorPotential μ K z+(jwLogEnergy μ).toReal≤b*jwAnnularProfile c r R z:=by
  let D:=jwAnnulus c r R
  let G:=fun z=>jwExteriorPotential μ K z+(jwLogEnergy μ).toReal
  let E:=sphere c r∩jwUnitBadBoundary μ K
  have hmE:MeasurableSet E:=isClosed_sphere.measurableSet.inter
    (jw_unitBadBoundary_measurable μ hK.measurableSet)
  have hCap:∀A⊆E,IsCompact A→jwLogCapacity A=0:=by
    intro A hA hAc
    by_cases hN:A.Nonempty
    · exact jw_equilibrium_nonEquality_compact_capacity_zero hK μ hμ hMin hFin hDiam hAc hN
        (fun y hy=>(hA hy).2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hN,jwLogCapacity_empty]
  have hOut:D⊆Kᶜ:=by
    intro w hw
    have hh:=(jwAnnulus_mem c w r R).mp hw
    exact hFree w hh.1 hh.2.le
  have hOutS:∀y∈sphere c R,y∉K:=by
    intro y hy
    have hh:‖y-c‖=R:=by simpa [mem_sphere,dist_eq_norm] using hy
    exact hFree y (by rw [hh];exact hR) (by rw [hh])
  have hH:HarmonicOnNhd G D:=fun w hw=>jwExteriorGreen_harmonicAt μ hK (hOut hw) _
  have hOL:∀y∈sphere c R,Tendsto G (𝓝[D] y) (𝓝 (G y)):=fun y hy=>
    ((jwExteriorGreen_harmonicAt μ hK (hOutS y hy) _).1.continuousAt).continuousWithinAt
  have hIL:∀y∈sphere c r,y∉E→Tendsto G (𝓝[D] y) (𝓝 0):=by
    intro y hy hE
    have hEq:jwLogPotential μ y=jwLogEnergy μ:=by
      by_contra hn
      exact hE ⟨hy,hInner hy,hn⟩
    exact (jw_equilibrium_green_boundary_limit hK μ hμ hMin hFin hEq
      (fun a ha=>hDiam y (hInner hy) a ha)).mono_left (nhdsWithin_mono _ hOut)
  obtain ⟨S,hS⟩:=hK.isBounded.subset_closedBall c
  let S':=max 0 S
  let B:=max 0 (Real.log (R+S')+(jwLogEnergy μ).toReal)
  have hB:0≤B:=le_max_left _ _
  have hSup:∀a∈K,‖a-c‖≤S':=by
    intro a ha
    exact (show ‖a-c‖≤S by simpa [mem_closedBall,dist_eq_norm] using hS ha).trans
      (le_max_right _ _)
  have hBound:∀z∈D,‖G z‖≤B:=fun z hz=>
    jw_equilibrium_green_radius_bound μ hK hμ hMin hFin c (le_max_left _ _)
      (hr.trans hR) hSup (hOut hz) ((jwAnnulus_mem c z r R).mp hz).2.le
  exact jw_actual_annular_harmonic_sandwich c hr hR G
    ((jwExteriorPotential_measurable μ K).add_const _) hH hB hBound hab hOuter hOL hmE
    inter_subset_left hCap hIL hz

theorem jw_equilibrium_annular_outer_bound_exists (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R)
    (hFree:∀x,r<‖x-c‖→‖x-c‖≤R→x∉K):
    ∃b≥0,∀y∈sphere c R,
      0≤jwExteriorPotential μ K y+(jwLogEnergy μ).toReal ∧
      jwExteriorPotential μ K y+(jwLogEnergy μ).toReal≤b:=by
  obtain ⟨S,hS⟩:=hK.isBounded.subset_closedBall c
  let S':=max 0 S
  let B:=max 0 (Real.log (R+S')+(jwLogEnergy μ).toReal)
  refine ⟨B,le_max_left _ _,?_⟩
  intro y hy
  have hN:‖y-c‖=R:=by simpa [mem_sphere,dist_eq_norm] using hy
  have hOut:y∉K:=hFree y (by rw [hN];exact hR) hN.le
  have hSup:∀a∈K,‖a-c‖≤S':=by
    intro a ha
    exact (show ‖a-c‖≤S by simpa [mem_closedBall,dist_eq_norm] using hS ha).trans
      (le_max_right _ _)
  have h0:=jw_equilibrium_green_nonnegative hK μ hμ hMin hFin y hOut
  have hU:=jw_equilibrium_green_radius_bound μ hK hμ hMin hFin c (le_max_left _ _)
    (hr.trans hR) hSup hOut hN.le
  rw [Real.norm_eq_abs,abs_of_nonneg h0] at hU
  exact ⟨h0,hU⟩

/-- True zero continuous approached trace on EVERY point of the
circular obstacle, including the polar exceptional points of the
raw equilibrium potential. No prior regularity theorem is assumed. -/
theorem jw_equilibrium_circular_boundary_regular (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈K,∀a∈K,‖x-a‖≤1)
    (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R)
    (hInner:sphere c r⊆K)(hFree:∀x,r<‖x-c‖→‖x-c‖≤R→x∉K)
    {y:ℂ}(hy:y∈sphere c r):
    Tendsto (fun z=>jwExteriorPotential μ K z+(jwLogEnergy μ).toReal)
      (𝓝[jwAnnulus c r R] y) (𝓝 0):=by
  obtain ⟨b,hb,hOuter⟩:=jw_equilibrium_annular_outer_bound_exists μ hK hμ hMin hFin c hr hR hFree
  have hEv:∀ᶠz in 𝓝[jwAnnulus c r R] y,z∈jwAnnulus c r R:=self_mem_nhdsWithin
  have hU:∀ᶠz in 𝓝[jwAnnulus c r R] y,
      jwExteriorPotential μ K z+(jwLogEnergy μ).toReal≤b*jwAnnularProfile c r R z:=
    hEv.mono (fun z hz=>(jw_equilibrium_annular_comparison μ hK hμ hMin hFin hDiam
      c hr hR hInner hFree hb hOuter hz).2)
  have hL:∀ᶠz in 𝓝[jwAnnulus c r R] y,0≤jwExteriorPotential μ K z+(jwLogEnergy μ).toReal:=
    hEv.mono (fun z hz=>by
      have hh:=(jwAnnulus_mem c z r R).mp hz
      exact jw_equilibrium_green_nonnegative hK μ hμ hMin hFin z (hFree z hh.1 hh.2.le))
  have hNot:y∉sphere c R:=by
    intro h
    have he:‖y-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hy
    have he':‖y-c‖=R:=by simpa [mem_sphere,dist_eq_norm] using h
    linarith
  have hT:=jwAnnularProfile_limit c hr hR (Or.inl hy)
  rw [Set.indicator_of_notMem hNot] at hT
  have hTop:Tendsto (fun z=>b*jwAnnularProfile c r R z)
      (𝓝[jwAnnulus c r R] y) (𝓝 0):=by simpa using tendsto_const_nhds.mul hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop hL hU

end Caloric.Actual
