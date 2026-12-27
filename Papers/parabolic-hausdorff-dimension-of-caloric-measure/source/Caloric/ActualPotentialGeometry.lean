import Caloric.ActualPotentialLossBound
import Caloric.ActualDyadicPotential

/-! Parabolic kernel geometry, all-center growth after restriction,
and off-diagonal continuity of the actual heat kernel. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem heatKernel_continuousAt_off_origin {n : ℕ} (z : Spatial n×ℝ)
    (hz : z≠(0,0)) : ContinuousAt (fun w=>heatKernel w.1 w.2) z := by
  by_cases hp : 0<z.2
  · exact heatKernel_posTime_continuousAt z hp
  by_cases hn : z.2<0
  · have he : (fun w : Spatial n×ℝ=>heatKernel w.1 w.2)=ᶠ[𝓝 z] (fun _=>0) := by
      filter_upwards [continuous_snd.continuousAt.eventually_lt_const hn] with w hw
      simp [heatKernel,not_lt.mpr hw.le]
    exact continuousAt_const.congr_of_eventuallyEq he
  · have ht : z.2=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
    have hx : z.1≠0 := by intro h;exact hz (Prod.ext h ht)
    let δ := ‖z.1‖/2
    have hδ : 0<δ := by unfold δ;exact half_pos (norm_pos_iff.mpr hx)
    have hnear : ∀ᶠ w in 𝓝 z,δ<‖w.1‖ :=
      continuous_fst.norm.continuousAt.eventually_const_lt
        (by unfold δ;linarith [norm_pos_iff.mpr hx])
    let B (w : Spatial n×ℝ) := heatTailConstant n*(√(max w.2 0))^3/δ^(n+3)
    have hBC : Continuous B := by unfold B;fun_prop
    have hB0 : B z=0 := by simp [B,ht]
    have hbound : ∀ᶠ w in 𝓝 z,heatKernel w.1 w.2≤B w := by
      filter_upwards [hnear] with w hw
      by_cases h : 0<w.2
      · unfold B
        rw [max_eq_left h.le]
        exact heatKernel_small_spatial_tail w.1 hδ h le_rfl hw.le
      · rw [heatKernel,if_neg h]
        unfold B
        exact div_nonneg (mul_nonneg (heatTailConstant_pos _).le (by positivity)) (by positivity)
    change Tendsto (fun w=>heatKernel w.1 w.2) (𝓝 z) (𝓝 (heatKernel z.1 z.2))
    rw [ht,show heatKernel z.1 0=0 by simp [heatKernel]]
    apply squeeze_zero' (Eventually.of_forall fun _=>heatKernel_nonneg _ _) hbound
    rw [←hB0]
    exact hBC.continuousAt

def heatSourceKernel {n : ℕ} (z w : SpaceTime n) :=
  heatKernel (w.1-z.1) (timeValue w.2-timeValue z.2)

theorem heatSourceKernel_measurable {n : ℕ} (z : SpaceTime n) :
    Measurable (heatSourceKernel z) := by
  unfold heatSourceKernel
  exact heatKernel_measurable.comp ((measurable_fst.sub measurable_const).prodMk
    ((continuous_timeValue.measurable.comp measurable_snd).sub_const _))

theorem heatSourceKernel_zero {n : ℕ} (z : SpaceTime n) : heatSourceKernel z z=0 := by
  simp [heatSourceKernel,heatKernel]

theorem heatSourceKernel_nonneg {n : ℕ} (z w : SpaceTime n) : 0≤heatSourceKernel z w :=
  heatKernel_nonneg _ _

theorem heatSourceKernel_continuousAt {n : ℕ} {z w : SpaceTime n} (h : z≠w) :
    ContinuousAt (fun z=>heatSourceKernel z w) z := by
  let F (z : SpaceTime n) : Spatial n×ℝ := (w.1-z.1,timeValue w.2-timeValue z.2)
  have hF : Continuous F := by unfold F;fun_prop
  have h0 : F z≠(0,0) := by
    intro hz
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    change w.1-z.1=0 at h₁
    change timeValue w.2-timeValue z.2=0 at h₂
    apply h
    refine Prod.ext (sub_eq_zero.mp h₁).symm ?_
    simpa using congrArg timeMake (sub_eq_zero.mp h₂).symm
  let H (v : Spatial n×ℝ) := heatKernel v.1 v.2
  have hH : ContinuousAt H (F z) := heatKernel_continuousAt_off_origin _ h0
  change ContinuousAt (H∘F) z
  exact hH.comp hF.continuousAt

theorem heatSourceKernel_decay {n : ℕ} {z w : SpaceTime n} (h : z≠w) :
    heatSourceKernel z w≤heatConstant n*gaussianPolynomialConstant n/(dist w z)^n := by
  let u := paraMake (w.1-z.1,timeValue w.2-timeValue z.2)
  have hd : dist u (paraMake (0,0))=dist w z := by
    rw [parabolic_dist,parabolic_dist]
    simp [u,paraMake]
  have hu : u≠paraMake (0,0) := by
    have h' : 0<dist u (paraMake (0,0)) := by rw [hd];exact dist_pos.mpr h.symm
    exact dist_pos.mp h'
  have h' := heatKernel_decay u hu
  rw [hd] at h'
  exact h'

/-- True all-center growth after restricting to a carrier. If an
arbitrary ball intersects the carrier, pick a real point of the
intersection and enlarge the radius twofold. If not, its restricted
measure is zero; no assumed global Frostman extension. -/
theorem restricted_all_center_growth {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (K : Set X) {r0 : ℝ}
    (C : ℝ≥0∞) {s : ℝ} (hs : 0<s)
    (h : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r0 → μ (ball x r)≤C*ENNReal.ofReal (r^s))
    (x : X) {r : ℝ} (hr : 0<r) (hr0 : 2*r < r0) :
    μ.restrict K (ball x r)≤(C*ENNReal.ofReal ((2:ℝ)^s))*ENNReal.ofReal (r^s) := by
  rw [Measure.restrict_apply measurableSet_ball]
  by_cases hK : (ball x r∩K).Nonempty
  · obtain ⟨y,hy⟩ := hK
    have hsub : ball x r∩K⊆ball y (2*r) := by
      intro w hw
      have hd : dist w x<r := hw.1
      have hd' : dist x y<r := by rw [dist_comm];exact hy.1
      change dist w y<2*r
      calc
        _≤dist w x+dist x y := dist_triangle w x y
        _<r+r := add_lt_add hd hd'
        _=2*r := by ring
    calc
      _≤μ (ball y (2*r)) := measure_mono hsub
      _≤C*ENNReal.ofReal ((2*r)^s) := h y hy.2 _ (by positivity) hr0
      _=_ := by rw [Real.mul_rpow (by norm_num) hr.le,ENNReal.ofReal_mul (by positivity),mul_assoc]
  · rw [Set.not_nonempty_iff_eq_empty.mp hK,measure_empty]
    exact zero_le

end Caloric.Actual
