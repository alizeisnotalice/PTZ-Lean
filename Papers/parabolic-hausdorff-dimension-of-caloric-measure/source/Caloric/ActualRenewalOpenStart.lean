import Caloric.ActualRenewalWindowPast
import Caloric.ActualRenewalStoppedCountable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Literal probability 1/27 of the newest independent clock being
open at a random input time, including arbitrary nonnegative weights
from the older clocks and all external data. Also exact rational
moment budget for the first-release argument. The bound 17/12 for
a placement mean-displacement at h≤1 uses an elementary pointwise
square and genuine variance 2h; it avoids the needless exact
Gaussian absolute first-moment integral. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 600000

/-- Conditioning on everything except the independent newest clock,
an input time may be arbitrary. Its newest-clock open carrier
still has exactly 1/27 of the weighted mass. -/
theorem renewal_open_random_start_mass {E:Type*}[MeasurableSpace E]
    (ν:Measure E)[SFinite ν](τ:E→ℝ)(hτ:Measurable τ)
    (F:E→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,{v:E×RenewalPhase|renewalActualOpenAt (τ v.1) v.2}.indicator
      (fun v=>F v.1) v ∂ν.prod renewalClockMeasure)=
      (∫⁻e,F e ∂ν)/27:=by
  let S:Set (E×RenewalPhase):={v|renewalActualOpenAt (τ v.1) v.2}
  have hS:MeasurableSet S:=((hτ.comp measurable_fst).prodMk measurable_snd)
    renewalActualOpenAt_joint_measurable
  let G:E×RenewalPhase→ℝ≥0∞:=S.indicator (fun v=>F v.1)
  have hG:Measurable G:=(hF.comp measurable_fst).indicator hS
  change (∫⁻v,G v ∂ν.prod renewalClockMeasure)=_
  rw [lintegral_prod _ hG.aemeasurable]
  have he:∀e,(∫⁻w,G (e,w) ∂renewalClockMeasure)=F e*(1/27):=by
    intro e
    change (∫⁻w,{w|renewalActualOpenAt (τ e) w}.indicator (fun _=>F e) w ∂renewalClockMeasure)=_
    have hw:MeasurableSet {w|renewalActualOpenAt (τ e) w}:=
      ((measurable_const:Measurable (fun _:RenewalPhase=>τ e)).prodMk measurable_id)
        renewalActualOpenAt_joint_measurable
    rw [lintegral_indicator_const hw,renewalActualOpenAt_fixed_law]
  simp_rw [he]
  rw [lintegral_mul_const'' _ hF.aemeasurable]
  simp [div_eq_mul_inv]

/-- Exact Gaussian centered second moment of the true variance-2h
placement law. At h=0 the distribution is a genuine atom and this
identity remains valid. -/
theorem renewal_centered_gaussian_second (h:ℝ≥0):
    (∫x:ℝ,x^2 ∂gaussianReal 0 (2*h))=2*(h:ℝ):=by
  have H:= variance_id_gaussianReal (μ:=0) (v:=2*h)
  rw [variance_eq_integral measurable_id.aemeasurable] at H
  simp only [id_eq] at H
  rw [integral_id_gaussianReal] at H
  simpa using H

/-- Explicit mean-displacement bound for Gaussian placements at any
remaining open duration h≤1. The root-free 17/12 bound is sufficient
for the manuscript's coefficient 3 after multiplication by 7/6. -/
theorem renewal_gaussian_placement_abs_budget (h:ℝ≥0)(hh:h≤1):
    (∫x:ℝ,|x| ∂gaussianReal 0 (2*h))≤17/12:=by
  let μ:=gaussianReal 0 (2*h)
  have hLp:MemLp (id:ℝ→ℝ) 2 μ:=memLp_id_gaussianReal (μ:=0) (v:=2*h) 2
  have hX:Integrable (id:ℝ→ℝ) μ:=hLp.integrable (by norm_num)
  have hS:Integrable (fun x:ℝ=>x^2) μ:=by
    exact hLp.integrable_sq
  have hA:Integrable (fun x:ℝ=>|x|) μ:=hX.abs
  have hPoint:∀x:ℝ,|x|≤x^2/3+3/4:=fun x=>by
    nlinarith [sq_nonneg (|x|-3/2),sq_abs x]
  have HI:=integral_mono hA ((hS.div_const 3).add (integrable_const (3/4:ℝ))) hPoint
  calc
    _≤∫x:ℝ,x^2/3+3/4 ∂μ:=HI
    _=(2*(h:ℝ))/3+3/4:=by
      rw [integral_add (hS.div_const 3) (integrable_const _),integral_div,
        integral_const,renewal_centered_gaussian_second]
      simp
    _≤17/12:=by
      have hh':(h:ℝ)≤1:=by exact_mod_cast hh
      linarith

/-- Pointwise discount subadditivity; applied to the genuine residual
h and free return, this reduces the source's Laplace defect to a
weighted sum of actual leg defects. -/
theorem renewalHazardWeight_add_le (a b:ℝ)(ha:0≤a)(hb:0≤b):
    renewalHazardWeight (a+b)≤renewalHazardWeight a+renewalHazardWeight b:=by
  have hA:0≤1-exp (-a):=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hB:0≤1-exp (-b):=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  unfold renewalHazardWeight
  rw [←ENNReal.ofReal_add hA hB]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_add,Real.exp_add]
  nlinarith [mul_nonneg hA hB]

theorem renewalHazardWeight_le_linear (a:ℝ)(ha:0≤a):
    renewalHazardWeight a≤ENNReal.ofReal a:=by
  unfold renewalHazardWeight
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-a)])

theorem renewal_first_edge_rational_budget {v:ℝ}(hv:0≤v)(hv1:v≤1):
    (7/6:ℝ)*(v^2+(17/12)*v)≤3*v:=by
  nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)]

end Caloric.Actual
