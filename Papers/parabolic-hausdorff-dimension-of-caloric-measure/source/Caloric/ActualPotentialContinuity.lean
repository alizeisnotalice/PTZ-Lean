import Caloric.ActualPotentialTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform local singularity control implies the actual physical
potential is globally bounded and continuous. Near/far decomposition
is performed at literal parabolic balls and actual Lebesgue-Bochner
integration over the source measure. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem actualPotential_continuous {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R) :
    Continuous (actualPotentialReal μ) := by
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform μ hs hC hR hG
  have hInt (z : SpaceTime n) := (hI z).1
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hrR,hsmall⟩ := heatSource_uniform_small_tail μ hs hC hR hG
    (ε:=ε/8) (by positivity)
  let A := ball z (r/2)
  let U₁ (y : SpaceTime n) := ∫ w in A,heatSourceKernel y w ∂μ
  let U₂ (y : SpaceTime n) := ∫ w in Aᶜ,heatSourceKernel y w ∂μ
  have hsplit (y : SpaceTime n) : U₁ y+U₂ y=actualPotentialReal μ y :=
    integral_add_compl measurableSet_ball (hInt y)
  have hnear (y : SpaceTime n) (hy : dist y z<r/4) : 0≤U₁ y ∧ U₁ y≤ε/8 := by
    have hsub : A⊆ball y r := by
      intro w hw
      have hd : dist w z<r/2 := hw
      have hd' : dist z y<r/4 := by rw [dist_comm];exact hy
      exact (dist_triangle w z y).trans_lt (by linarith)
    have hbound : (∫⁻ w in A,ENNReal.ofReal (heatSourceKernel y w) ∂μ)≤ENNReal.ofReal (ε/8) :=
      (lintegral_mono_set hsub).trans (hsmall y)
    have hIntA : Integrable (heatSourceKernel y) (μ.restrict A) := (hInt y).integrableOn
    have he : ENNReal.ofReal (U₁ y)=∫⁻ w in A,ENNReal.ofReal (heatSourceKernel y w) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hIntA (ae_of_all _ (heatSourceKernel_nonneg y))
    exact ⟨integral_nonneg (heatSourceKernel_nonneg y),
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (he.trans_le hbound)⟩
  have hzsmall := hnear z (by rw [dist_self];positivity)
  let B : ℝ := heatDecayConstant n/(r/4)^n
  have hB : 0≤B := by unfold B;exact div_nonneg (heatDecayConstant_pos _).le (by positivity)
  have hU₂ : ContinuousAt U₂ z := by
    unfold U₂ ContinuousAt
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>B)
    · exact Eventually.of_forall (fun y=>(heatSourceKernel_measurable y).aestronglyMeasurable)
    · filter_upwards [ball_mem_nhds z (show 0<r/4 by positivity)] with y hy
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
      have hy' : dist y z<r/4 := hy
      have hd : r/2≤dist w z := le_of_not_gt hw
      have hw' : r/4≤dist w y := by linarith [dist_triangle w y z]
      rw [Real.norm_of_nonneg (heatSourceKernel_nonneg y w)]
      exact heatSource_far_bound (by positivity) hw'
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
      have hd : r/2≤dist w z := le_of_not_gt hw
      have hn : z≠w := (dist_pos.mp ((half_pos hr).trans_le hd)).symm
      exact (heatSourceKernel_continuousAt hn).tendsto
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hU₂ (ε/2) (by positivity)
  refine ⟨min δ (r/4),lt_min hδ (by positivity),?_⟩
  intro y hy
  have hdy := hδ' (hy.trans_le (min_le_left _ _))
  have hynear := hnear y (hy.trans_le (min_le_right _ _))
  rw [Real.dist_eq,←hsplit y,←hsplit z]
  rw [Real.dist_eq] at hdy
  apply abs_lt.mpr
  have hdy' := abs_lt.mp hdy
  constructor <;> linarith [hynear.1,hynear.2,hzsmall.1,hzsmall.2,hdy'.1,hdy'.2]

/-- The actual real potential is a bounded continuous test at each
fixed time, so it can be fed directly to the proved deterministic
Markov receiver. The bound and continuity derive from genuine
uniform Frostman growth, not hypotheses about the potential. -/
def potentialBCF {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R) (t : ℝ) :
    BoundedContinuousFunction (Spatial n) ℝ := by
  let h := heatSource_integrable_uniform μ hs hC hR hG
  let M := Classical.choose h
  have hM := Classical.choose_spec h
  let f (x : Spatial n) := actualPotentialReal μ (paraMake (x,t))
  have hf : Continuous f := by
    exact (actualPotential_continuous μ hs hC hR hG).comp
      (continuous_paraMake.comp (continuous_id.prodMk continuous_const))
  exact BoundedContinuousFunction.ofNormedAddCommGroup f hf M (fun x=>by
    have hbound := hM.2 (paraMake (x,t))
    change ‖actualPotentialReal μ (paraMake (x,t))‖≤M
    rw [Real.norm_of_nonneg hbound.2.1]
    exact hbound.2.2)

@[simp] theorem potentialBCF_apply {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R) (t : ℝ) (x : Spatial n) :
    potentialBCF μ hs hC hR hG t x=actualPotentialReal μ (paraMake (x,t)) := rfl

end Caloric.Actual
