import Caloric.ActualSmoothedRateBudget

/-! Actual uniform positive-time-halfspace smoothing bound and
subprobability mass. These are global physical estimates, not
additional analytic hypotheses in the final rate argument. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem elapsedExitMeasure_univ_le_one {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (c : Clock) (z : SpaceTime n) :
    elapsedExitMeasure P c Ω z univ≤1 := by
  letI := hP.probability
  unfold elapsedExitMeasure
  rw [Measure.map_apply (elapsedExitPoint_measurable hΩ z) MeasurableSet.univ,
    preimage_univ]
  exact (Measure.restrict_le_self (s:=finiteExitSet c Ω z) (μ:=P) univ).trans_eq (by simp)

theorem actualSmoothGreen_upper {n : ℕ} (μ : Measure (SpaceTime n)) {ε K : ℝ}
    (hε : 0<ε) (hG : LocallyIntegrable (ordinaryGreen μ) volume) (z : Spatial n×ℝ)
    (hb : ∀ y,actualMollifier n ε (z-y)≠0 → ordinaryGreen μ y≤K) :
    actualSmoothGreen μ ε z≤K := by
  have hpoint : ∀ y : Spatial n×ℝ,
      ordinaryGreen μ y*actualMollifier n ε (z-y)≤
        K*actualMollifier n ε (z-y) := by
    intro y
    by_cases hy:actualMollifier n ε (z-y)=0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (hb y hy) (actualMollifier_nonneg hε _)
  have hi : Integrable (fun y=>actualMollifier n ε (z-y)) := by
    have hc : Continuous (fun y : Spatial n×ℝ=>actualMollifier n ε (z-y)) :=
      (actualMollifier_contDiff n ε).continuous.comp (continuous_const.sub continuous_id)
    have hC' := (actualMollifier_compact hε).comp_homeomorph (Homeomorph.subLeft z)
    exact hc.integrable_of_hasCompactSupport hC'
  calc
    _≤∫ y,K*actualMollifier n ε (z-y) := integral_mono
      (actualSmoothGreen_integrand_integrable hε μ hG z) (hi.const_mul _) hpoint
    _=_ := by rw [integral_const_mul,actualMollifier_shift_mass hε,mul_one]

theorem actualSmoothV_positive_halfspace {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {ε T : ℝ} (hε : 0<ε) (he1 : ε≤1) (hT : 0<T) (heT : ε^2≤T/2)
    (z : Spatial n×ℝ) (ht : T≤z.2) :
    actualSmoothV (elapsedExitMeasure P .forward Ω (originST n)) ε z≤
      (4*π*(T/2))^(-(n:ℝ)/2)+1 := by
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  let K := (4*π*(T/2))^(-(n:ℝ)/2)
  have hG := ordinaryGreen_locallyIntegrable hP hΩ hΩC hz
  have hM : actualSmoothGreen μ ε z≤K := by
    apply actualSmoothGreen_upper μ hε hG z
    intro y hy
    have H := actualMollifier_support_radius hε hy
    have htim : |z.2-y.2|<ε^2 := H.2
    have hTy : T/2≤y.2 := by linarith [(abs_lt.mp htim).2]
    have hy0 : 0<y.2 := (by positivity : 0<T/2).trans_le hTy
    have hOrd := (ordinaryGreen_bounds hP hΩ hΩC hz y).2
    have hPref := heatKernel_le_prefactor y.1 hy0
    have hbase : 4*π*(T/2)≤4*π*y.2 :=
      mul_le_mul_of_nonneg_left hTy (by positivity)
    exact hOrd.trans (hPref.trans (Real.rpow_le_rpow_of_nonpos
      (by positivity) hbase (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))))
  have he4 : ε^4≤1 := by simpa using pow_le_pow_left₀ hε.le he1 4
  exact add_le_add hM he4

end Caloric.Actual
