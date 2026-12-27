import Caloric.ActualJWEquilibriumEnvelope

/-! Genuine equilibrium domination for the *signed* logarithmic
potential off its support, derived via the actual compact maximum
principle and boundary cap. On a diameter-one compact carrier, the
signed kernel agrees with the normalized positive kernel, so the
Green-candidate is zero except on the actual capacity-zero exceptional
sublevels already proved by the energy variation receiver.

No claim that the Green-candidate represents Brownian harmonic
measure yet; one must identify boundary polar sets and the actual
Perron/Green representation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_upperEnvelope_localMean (μ:Measure ℂ)[IsFiniteMeasure μ]
    (hS:IsCompact μ.support){c R R₀:ℝ}
    (hRad:∀a∈μ.support,‖a‖≤R₀)
    {z:ℂ}(hz:z∈ball (0:ℂ) R)(hzS:z∉μ.support):
    ∃r>0,sphere z r⊆closedBall (0:ℂ) R ∧
      CircleIntegrable (jwEquilibriumUpperEnvelope μ c) z r ∧
      Real.circleAverage (jwEquilibriumUpperEnvelope μ c) z r=
        jwEquilibriumUpperEnvelope μ c z:=by
  obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hS hzS
  have hzR:‖z‖<R:=by simpa [mem_ball,dist_zero_right] using hz
  let r:=min (δ/2) ((R-‖z‖)/2)
  have hr:0<r:=lt_min (half_pos hδ) (half_pos (sub_pos.mpr hzR))
  have hrδ:r≤δ/2:=min_le_left _ _
  have hrR:r≤(R-‖z‖)/2:=min_le_right _ _
  have hOut:∀w∈sphere z r,w∉μ.support:=by
    intro w hw hws
    have h:=hSep w hws
    have he:‖z-w‖=r:=by
      have hh:=mem_sphere.mp hw
      simpa [dist_eq_norm,norm_sub_rev z w] using hh
    linarith
  have hSub:sphere z r⊆closedBall (0:ℂ) R:=by
    intro w hw
    have hN:‖w-z‖=r:=by simpa [dist_eq_norm] using mem_sphere.mp hw
    have hT:=norm_add_le (w-z) z
    rw [sub_add_cancel,hN] at hT
    exact mem_closedBall.mpr (by rw [dist_zero_right];linarith)
  have hEq:EqOn (jwEquilibriumUpperEnvelope μ c)
      (fun w=> -jwExteriorPotential μ μ.support w) (sphere z |r|):=by
    intro w hw
    have hwo:w∉μ.support:=hOut w (by simpa [abs_of_pos hr] using hw)
    simp [jwEquilibriumUpperEnvelope,hwo]
  have hI:CircleIntegrable (jwEquilibriumUpperEnvelope μ c) z r:=
    ((jw_upperEnvelope_continuousOn μ hS c).mono
      (fun w hw=>hOut w (by simpa [abs_of_pos hr] using hw))).circleIntegrable'
  have hSep':∀a∈μ.support,r+δ/2≤‖z-a‖:=fun a ha=>by linarith [hSep a ha]
  have hMean:=jwExteriorPotential_circleMean μ hS hr (half_pos hδ) hSep' hRad
  refine ⟨r,hr,hSub,hI,?_⟩
  rw [Real.circleAverage_congr_sphere hEq,jwEquilibriumUpperEnvelope,if_neg hzS]
  have he:(fun w:ℂ=> -jwExteriorPotential μ μ.support w)=
      (fun w=> (-1:ℝ) • jwExteriorPotential μ μ.support w):=by funext w;simp
  rw [he,Real.circleAverage_fun_smul,hMean]
  simp

theorem jw_upperEnvelope_global_cap (μ:Measure ℂ)[IsFiniteMeasure μ]
    (hS:IsCompact μ.support){c:ℝ≥0∞}(hc:c≠∞)
    (hFin:∀z,jwLogPotential μ z≠∞)
    (hNear:∀x₀∈μ.support,∀ε>0,∃δ>0,∀z∈ball x₀ δ,
      jwLogPotential μ z≤c+ENNReal.ofReal ε):
    ∀z,jwEquilibriumUpperEnvelope μ c.toReal z≤c.toReal:=by
  have hU:=jw_upperEnvelope_usc μ hS hc hFin hNear
  obtain ⟨R₀,hR₀⟩:=hS.isBounded.subset_closedBall (0:ℂ)
  have hRad:∀a∈μ.support,‖a‖≤R₀:=fun a ha=>by
    simpa [dist_zero_right] using mem_closedBall.mp (hR₀ ha)
  intro z
  let R:=max (R₀+2) (‖z‖+1)
  have hR:0<R:=(by positivity:0<‖z‖+1).trans_le (le_max_right _ _)
  have hRbig:R₀+1≤R:=by
    have h:=le_max_left (R₀+2) (‖z‖+1)
    linarith
  have hRz:‖z‖≤R:=by
    have h:=le_max_right (R₀+2) (‖z‖+1)
    linarith
  apply jw_usc_localMean_max hU hR (S:=μ.support)
  · intro a ha
    simp [jwEquilibriumUpperEnvelope,ha]
  · intro a ha
    have hA:‖a‖=R:=by simpa [dist_zero_right] using mem_sphere.mp ha
    apply (jw_upperEnvelope_far_le_zero μ hS hRad (z:=a) (by linarith)).trans
    exact ENNReal.toReal_nonneg
  · exact fun a ha hA=>jw_upperEnvelope_localMean μ hS hRad ha hA
  · exact mem_closedBall.mpr (by simpa [dist_zero_right] using hRz)

/-- Literal positivity of the exterior planar equilibrium Green
candidate G(z)=γ+∫ log|z-a| dμ(a), for every z outside the given
actual compact K. Requires no boundary regularity. -/
theorem jw_equilibrium_green_nonnegative {K:Set ℂ}(hK:IsCompact K)
    (μ:Measure ℂ)[IsProbabilityMeasure μ](hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞):
    ∀z∉K,0≤jwExteriorPotential μ K z+(jwLogEnergy μ).toReal:=by
  obtain ⟨hC,hN⟩:=jw_support_compact_nonempty μ hK hμ
  obtain ⟨hF,hNear⟩:=jw_equilibrium_boundary_cap hK μ hμ hMin hFin
  have hEnv:=jw_upperEnvelope_global_cap μ hC hFin hF hNear
  have hSub:μ.support⊆K:=Measure.support_subset_of_isClosed hK.isClosed (ae_iff.mpr hμ)
  have hRestr:μ.restrict K=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  intro z hz
  have hZS:z∉μ.support:=fun h=>hz (hSub h)
  have hP:=hEnv z
  rw [jwEquilibriumUpperEnvelope,if_neg hZS,jwExteriorPotential,jw_restrict_support_eq] at hP
  rw [jwExteriorPotential,hRestr]
  linarith

end Caloric.Actual
