import Caloric.ActualIntervalExitLaw
import Caloric.ActualAnchorLiteralDelay

import Mathlib.Analysis.Real.Pi.Bounds

/-! Draft exact one-sided first-passage density bound, and domination
of true interval endpoint hitting-time laws by the free point-return
law. These are foundations of the short killed-interval estimate,
without requiring a Fourier sine kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

theorem rayDensity_half_inverse {b t : ℝ} (hb : 0≤b) (ht : 0<t) :
    rayDensity b t≤1/(2*t) := by
  let u := b/√t
  have hu : 0≤u := div_nonneg hb (sqrt_nonneg _)
  have hS : 0<√t := sqrt_pos.2 ht
  have hP : 1≤√π := by
    nlinarith [sq_sqrt pi_pos.le,sqrt_nonneg π,Real.pi_gt_three]
  have hA : u≤exp (u^2/4) := by
    have h := Real.add_one_le_exp (u^2/4)
    nlinarith [sq_nonneg (u-2)]
  have hB : u*exp (-u^2/4)≤1 := by
    apply (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans
    rw [←Real.exp_add]
    rw [show u^2/4+ -u^2/4=0 by ring,Real.exp_zero]
  have hDen : √(4*π*t^3)=2*√π*t*√t := by
    have hh : (2*√π*t*√t)^2=4*π*t^3 := by
      simp only [mul_pow,sq_sqrt pi_pos.le,sq_sqrt ht.le]
      ring
    rw [←hh,sqrt_sq (by positivity)]
  have hArg : -b^2/(4*t)=-u^2/4 := by
    unfold u
    rw [div_pow,sq_sqrt ht.le]
    ring
  unfold rayDensity
  rw [if_pos ht,hDen,hArg]
  have hEq : b/(2*√π*t*√t)*exp (-u^2/4)=
      (u*exp (-u^2/4))/(2*√π*t) := by
    unfold u
    field_simp [hS.ne',ne_of_gt (sqrt_pos.2 pi_pos),ht.ne'] <;> ring
  rw [hEq]
  apply (div_le_div_of_nonneg_right hB (by positivity)).trans
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hP ht.le]

/-- A real Borel subprobability of physical exits through endpoint b,
with true first-exit duration as its coordinate. -/
def intervalRightTimeLaw (a b : ℝ) (z : SpaceTime 1) : Measure ℝ :=
  Measure.map (fun p : SpatialPath 1=>(exitTime .forward (intervalDomain a b) z p).toReal)
    ((wienerMeasure 1).restrict
      {p|exitTime .forward (intervalDomain a b) z p≠⊤ ∧ exactIntervalEnd a b z p=b})

theorem intervalRightTimeLaw_le_ray {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    intervalRightTimeLaw a b z≤rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (b-z.1 0) := by
  let P := wienerMeasure 1
  let Ω := intervalDomain a b
  let A := {p : SpatialPath 1|exitTime .forward Ω z p≠⊤∧exactIntervalEnd a b z p=b}
  let x : Spatial 1 := WithLp.toLp 2 (fun _=>b)
  let R := rayDomain (0:Fin 1) (b-z.1 0)
  let τ (p : SpatialPath 1) := exitTime .forward Ω z p
  let σ (p : SpatialPath 1) := exitTime .forward R (rayPole 1) p
  have hA : MeasurableSet A := (measurableSet_eq_fun (exitTime_measurable (c:=.forward) (intervalDomain_open a b) z)
    measurable_const).compl.inter (measurableSet_eq_fun (exactIntervalEnd_measurable a b z) measurable_const)
  have hτ := exitTime_measurable (c:=.forward) (intervalDomain_open a b) z
  have hσ := exitTime_measurable (c:=.forward) (rayDomain_open (0:Fin 1) (b-z.1 0)) (rayPole 1)
  have hEq : τ=ᵐ[P.restrict A] σ := by
    filter_upwards [ae_restrict_mem hA,(wiener_zero_ae (wienerLaw_actual 1)).filter_mono ae_restrict_le] with p hp hzero
    have hL : τ p≤pointReturnTime x z p :=
      actual_exitTime_domain_mono (c:=.forward) (intervalDomain_open a b) (pointReturnDomain_open x)
        (fun w hw he=>by
          have hh := congrArg (fun y : Spatial 1=>y 0) he
          simp [x] at hh
          exact hw.2.not_ge hh.ge) z p
    have hPoint : (trajectory .forward z p (τ p).toNNReal).1=x := by
      ext i
      have hi : i=0 := Subsingleton.elim _ _
      subst i
      exact hp.2
    have hU := (exitTime_le_iff_hit (c:=.forward) (pointReturnDomain_open x) z p (τ p).toNNReal).2
      ⟨_,le_rfl,by simpa [hitTimes,pointReturnDomain] using hPoint⟩
    have hu : pointReturnTime x z p≤τ p := by
      have hfin : τ p≠⊤ := hp.1
      change pointReturnTime x z p≤(↑(τ p).toNNReal:ℝ≥0∞) at hU
      rwa [ENNReal.coe_toNNReal hfin] at hU
    rw [le_antisymm hL hu,ray_to_point_return hzero (show z.1 0<x 0 from hz.2)]
  have hfin : P.restrict (finiteExitSet .forward R (rayPole 1))=P :=
    Measure.restrict_eq_self_of_ae_mem (actual_ray_hit_finite_ae
      (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hz.2))
  unfold intervalRightTimeLaw rayHitTimeLaw
  change Measure.map (fun p=>(τ p).toReal) (P.restrict A)≤
    Measure.map (fun p=>(σ p).toReal) (P.restrict (finiteExitSet .forward R (rayPole 1)))
  have hEqReal : (fun p=>(τ p).toReal)=ᵐ[P.restrict A](fun p=>(σ p).toReal) :=
    hEq.mono (fun p h=>congrArg ENNReal.toReal h)
  rw [Measure.map_congr hEqReal,hfin]
  exact Measure.map_mono (Measure.restrict_le_self) (ENNReal.measurable_toReal.comp hσ)

end Caloric.Actual
