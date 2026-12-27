import Caloric.ActualCenteredPowerIntegral
import Caloric.ActualKernelTaylor
import Caloric.ActualContactCarrier

/-! Literal physical past heat kernel and spatial gradient. At a density
center both are genuinely integrable; the gradient is not assumed to
be a derivative of the nonlocal potential at all centers. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace Caloric.Actual
open Set Metric Real Filter MeasureTheory

def pastHeat {n : ℕ} (z y : SpaceTime n) : ℝ :=
  heatKernel (z.1-y.1) (timeValue z.2-timeValue y.2)

def pastGradient {n : ℕ} (z y : SpaceTime n) : Spatial n :=
  heatSpatialGradient (z.1-y.1) (timeValue z.2-timeValue y.2)

def paraShift {n : ℕ} (z : SpaceTime n) (h : Spatial n) (b : ℝ) : SpaceTime n :=
  paraMake (z.1+h,timeValue z.2+b)

theorem paraShift_dist {n : ℕ} (z : SpaceTime n) (h : Spatial n) (b : ℝ) :
    dist (paraShift z h b) z=parabolicRadius h b := by
  rw [parabolic_dist,parabolicRadius]
  simp [paraShift,paraMake]

theorem paraShift_time {n : ℕ} (z : SpaceTime n) (h : Spatial n) (b : ℝ) :
    timeValue (paraShift z h b).2=timeValue z.2+b := by simp [paraShift,paraMake]

theorem pastHeat_measurable {n : ℕ} (z : SpaceTime n) : Measurable (pastHeat z) := by
  exact heatKernel_measurable.comp ((measurable_const.sub measurable_fst).prodMk
    (measurable_const.sub (continuous_timeValue.measurable.comp measurable_snd)))

theorem pastGradient_measurable {n : ℕ} (z : SpaceTime n) : Measurable (pastGradient z) := by
  let t (y : SpaceTime n) := timeValue z.2-timeValue y.2
  let x (y : SpaceTime n) := z.1-y.1
  have ht : Measurable t := measurable_const.sub (continuous_timeValue.measurable.comp measurable_snd)
  have hx : Measurable x := measurable_const.sub measurable_fst
  have hw : Measurable (pastHeat z) := pastHeat_measurable z
  change Measurable (fun y=>if 0<t y then (-pastHeat z y/(2*t y)) • x y else 0)
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    ((hw.neg.div (measurable_const.mul ht)).smul hx) measurable_const

theorem pastHeat_nonneg {n : ℕ} (z y : SpaceTime n) : 0≤pastHeat z y :=
  heatKernel_nonneg _ _

@[simp] theorem pastHeat_self {n : ℕ} (z : SpaceTime n) : pastHeat z z=0 := by
  simp [pastHeat,heatKernel]
@[simp] theorem pastGradient_self {n : ℕ} (z : SpaceTime n) : pastGradient z z=0 := by
  simp [pastGradient,heatSpatialGradient]

def gradientDecayConstant (n : ℕ) := heatDerivativeConstant n 1 1/2

def remainderDecayConstant (n : ℕ) :=
  (2:ℝ)^(n+2)*(spatialSecondConstant n+timeFirstConstant n)

theorem gradientDecayConstant_pos (n : ℕ) : 0<gradientDecayConstant n :=
  div_pos (heatDerivativeConstant_pos _ _ _) (by norm_num)
theorem remainderDecayConstant_pos (n : ℕ) : 0<remainderDecayConstant n :=
  mul_pos (by positivity) (add_pos (spatialSecondConstant_pos _) (timeFirstConstant_pos _))

theorem pastHeat_norm_decay {n : ℕ} (z y : SpaceTime n) (hne : y≠z) :
    ‖pastHeat z y‖≤heatDecayConstant n/(dist y z)^n := by
  rw [Real.norm_of_nonneg (pastHeat_nonneg _ _)]
  have h := heatSourceKernel_decay (z:=y) (w:=z) hne
  simpa [pastHeat,heatSourceKernel,heatDecayConstant,dist_comm] using h

theorem pastGradient_norm_decay {n : ℕ} (z y : SpaceTime n) :
    ‖pastGradient z y‖≤gradientDecayConstant n/(dist y z)^(n+1) := by
  by_cases ht:0<timeValue z.2-timeValue y.2
  · have h := heatSpatialGradient_decay (z.1-y.1) ht
    rw [dist_comm y z,parabolic_dist,abs_of_pos ht]
    unfold gradientDecayConstant pastGradient
    exact h.trans_eq (by ring)
  · simp [pastGradient,heatSpatialGradient,ht]
    exact div_nonneg (gradientDecayConstant_pos _).le (by positivity)

/-- The actual parabolic Taylor remainder, expressed at two true
space-time points with arbitrary time increments. -/
theorem pastHeat_remainder {n : ℕ} (z y : SpaceTime n) (h : Spatial n) (b : ℝ)
    {r : ℝ} (hr : 0<r) (hh : ‖h‖≤r) (hb : |b|≤r^2)
    (hfar : 2*r≤dist y z) :
    |pastHeat (paraShift z h b) y-pastHeat z y-⟪pastGradient z y,h⟫_ℝ| ≤
      r^2*remainderDecayConstant n/(dist y z)^(n+2) := by
  have he : parabolicRadius (z.1-y.1) (timeValue z.2-timeValue y.2)=dist y z := by
    rw [dist_comm y z,parabolic_dist,parabolicRadius]
  have hfar' : 2*r≤parabolicRadius (z.1-y.1) (timeValue z.2-timeValue y.2) := by rwa [he]
  have H := heatKernel_parabolic_remainder (z.1-y.1) h
    (timeValue z.2-timeValue y.2) b hr hh hb hfar'
  rw [he] at H
  have hx : (z.1+h)-y.1=(z.1-y.1)+h := by abel
  have ht : (timeValue z.2+b)-timeValue y.2=(timeValue z.2-timeValue y.2)+b := by ring
  simpa [pastHeat,pastGradient,paraShift,paraMake,hx,ht,remainderDecayConstant] using H

theorem pastHeat_integrable_from_convolution {n : ℕ} (μ : Measure (SpaceTime n)) (z : SpaceTime n)
    (h : exitConvolution μ (timeValue z.2) z.1≠∞) :
    Integrable (pastHeat z) μ := by
  refine ⟨(pastHeat_measurable z).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he : (fun y=>ENNReal.ofReal ‖pastHeat z y‖)=fun y=>ENNReal.ofReal (pastHeat z y) := by
    funext y;rw [Real.norm_of_nonneg (pastHeat_nonneg _ _)]
  rw [he]
  exact lt_top_iff_ne_top.mpr h

theorem pastHeat_integral_eq_convolution {n : ℕ} (μ : Measure (SpaceTime n)) (z : SpaceTime n)
    (h : exitConvolution μ (timeValue z.2) z.1≠∞) :
    (∫ y,pastHeat z y ∂μ)=(exitConvolution μ (timeValue z.2) z.1).toReal := by
  have hi := pastHeat_integrable_from_convolution μ z h
  have h' := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (pastHeat_nonneg z))
  have he : ENNReal.ofReal (∫ y,pastHeat z y ∂μ)=exitConvolution μ (timeValue z.2) z.1 := h'
  have hh := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (pastHeat_nonneg z))] using hh

theorem pastGradient_integrable {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    (z : SpaceTime n) {s C : ℝ} (hs : ((n+1:ℕ):ℝ)<s)
    (hMass : ∀ ρ : ℝ,0<ρ → μ (ball z ρ)≤ENNReal.ofReal C*ENNReal.ofReal (ρ^s)) :
    Integrable (pastGradient z) μ :=
  actual_centered_integrable μ z (pastGradient z) (pastGradient_measurable z).aestronglyMeasurable
    (pastGradient_self z) (n+1) hs (gradientDecayConstant_pos _).le hMass
    (fun y _=>pastGradient_norm_decay z y)

end Caloric.Actual
