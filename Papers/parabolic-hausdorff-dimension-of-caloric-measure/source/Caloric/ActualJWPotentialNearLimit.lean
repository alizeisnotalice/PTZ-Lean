import Caloric.ActualJWPotentialBoundary
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual nearest-support uniform local upper cap, valid also for
irregular compacts. The lower-semicontinuous potential need not be
continuous at arbitrary boundary points; this theorem states precisely
the upper limit bound by the equilibrium energy, not by U(x₀). -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

theorem jw_support_compact_nonempty (μ:Measure X)[IsProbabilityMeasure μ]
    {K:Set X}(hK:IsCompact K)(hμ:μ Kᶜ=0):
    IsCompact μ.support ∧ μ.support.Nonempty:=by
  have hS:μ.support⊆K:=Measure.support_subset_of_isClosed hK.isClosed
    (ae_iff.mpr hμ)
  have hC:IsCompact μ.support:=hK.of_isClosed_subset Measure.isClosed_support hS
  have hN:μ.support.Nonempty:=by
    by_contra! h
    have he:μ.support=∅:=h
    have hz:=Measure.measure_compl_support (μ:=μ)
    rw [he,compl_empty,measure_univ] at hz
    exact one_ne_zero hz
  exact ⟨hC,hN⟩

theorem jw_nearest_support_exists (μ:Measure X) (hC:IsCompact μ.support)
    (hN:μ.support.Nonempty)(x:X):
    ∃y∈μ.support,∀a∈μ.support,dist x y≤dist x a:=by
  obtain ⟨y,hy,hEq⟩:=hC.exists_infDist_eq_dist hN x
  refine ⟨y,hy,fun a ha=>?_⟩
  rw [←hEq]
  exact infDist_le_dist_of_mem ha

theorem jw_measure_small_ball (μ:Measure X)[IsFiniteMeasure μ]
    [NullSingletonClass μ](x:X){ε:ℝ≥0∞}(hε:0<ε):
    ∃ρ>0,μ (ball x ρ)<ε:=by
  have hInter:(⋂r>0,ball x r)={x}:=by
    ext y
    simp only [mem_iInter,mem_ball,mem_singleton_iff]
    constructor
    · intro h
      by_contra hy
      exact (lt_irrefl _) (h (dist y x) (dist_pos.mpr hy))
    · rintro rfl r hr
      simpa using hr
  have hT:Tendsto (fun r:ℝ=>μ (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have hh:=tendsto_measure_biInter_gt (μ:=μ) (s:=fun r:ℝ=>ball x r)
      (a:=0) (fun r _=>measurableSet_ball.nullMeasurableSet)
      (fun i j _ hij=>ball_subset_ball hij) ⟨1,zero_lt_one,measure_ne_top μ _⟩
    rwa [hInter,measure_singleton] at hh
  have hE:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),μ (ball x r)<ε:=hT.eventually (Iio_mem_nhds hε)
  have hR:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),r∈Ioi (0:ℝ):=self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩:∃r:ℝ,0<r∧μ (ball x r)<ε:=(hR.and hE).exists
  exact ⟨r,hr,h⟩

theorem jw_potential_finite_global_of_support (μ:Measure X)[IsProbabilityMeasure μ]
    (hC:IsCompact μ.support)(hN:μ.support.Nonempty){c:ℝ≥0∞}(hc:c≠∞)
    (hS:∀x∈μ.support,jwLogPotential μ x≤c):
    ∀x,jwLogPotential μ x≠∞:=by
  intro x
  obtain ⟨y,hy,hNear⟩:=jw_nearest_support_exists μ hC hN x
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hc,ENNReal.ofReal_ne_top⟩)
    ((jw_potential_nearest_cap μ hNear).trans (add_le_add (hS y hy) le_rfl))

theorem jw_potential_support_neighborhood_cap (μ:Measure X)[IsProbabilityMeasure μ]
    [NullSingletonClass μ](hC:IsCompact μ.support)(hN:μ.support.Nonempty)
    {c:ℝ≥0∞}(hS:∀x∈μ.support,jwLogPotential μ x≤c)
    {x₀:X}(hx₀:x₀∈μ.support){ε:ℝ}(hε:0<ε):
    ∃δ>0,∀x∈ball x₀ δ,jwLogPotential μ x≤c+ENNReal.ofReal ε:=by
  let s:=ε/2
  have hs:0<s:=half_pos hε
  obtain ⟨ρ,hρ,hSmall⟩:=jw_measure_small_ball μ x₀
    (ε:=ENNReal.ofReal s) (ENNReal.ofReal_pos.mpr hs)
  let δ:=min (ρ/2) (s*ρ/2)
  have hδ:0<δ:=lt_min (half_pos hρ) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have hxR:dist x x₀<δ:=mem_ball.mp hx
  obtain ⟨y,hy,hNear⟩:=jw_nearest_support_exists μ hC hN x
  have hxy:dist x y≤s*ρ/2:=
    (hNear x₀ hx₀).trans ((le_of_lt hxR).trans (min_le_right _ _))
  have hxB:dist x x₀≤ρ/2:=(le_of_lt hxR).trans (min_le_left _ _)
  have hLocal:=jw_potential_nearest_local_cap μ hρ hs.le hxB hxy hNear
  have hLog:ENNReal.ofReal (Real.log 2)≤1:=by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))])
  have hLoss:ENNReal.ofReal (Real.log 2)*μ (ball x₀ ρ)≤ENNReal.ofReal s:=by
    calc
      _≤1*μ (ball x₀ ρ):=by gcongr
      _≤ENNReal.ofReal s:=by simpa using hSmall.le
  refine hLocal.trans ?_
  calc
    _≤c+(ENNReal.ofReal s+ENNReal.ofReal s):=
      add_le_add (hS y hy) (add_le_add hLoss le_rfl)
    _=c+ENNReal.ofReal ε:=by
      rw [←ENNReal.ofReal_add hs.le hs.le]
      congr 2
      unfold s
      ring

/-- Actual finite-energy equilibrium has finite potential everywhere
and boundary limsup no larger than the Robin constant. -/
theorem jw_equilibrium_boundary_cap {K:Set X}(hK:IsCompact K)
    (μ:Measure X)[IsProbabilityMeasure μ](hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞):
    (∀x,jwLogPotential μ x≠∞) ∧
    ∀x₀∈μ.support,∀ε>0,∃δ>0,∀x∈ball x₀ δ,
      jwLogPotential μ x≤jwLogEnergy μ+ENNReal.ofReal ε:=by
  obtain ⟨hC,hN⟩:=jw_support_compact_nonempty μ hK hμ
  obtain ⟨hS,hNa⟩:=jw_equilibrium_support_cap_and_atomless μ hμ hMin hFin
  letI:=hNa
  exact ⟨jw_potential_finite_global_of_support μ hC hN hFin hS,
    fun x₀ hx₀ ε hε=>jw_potential_support_neighborhood_cap μ hC hN hS hx₀ hε⟩

end Caloric.Actual
