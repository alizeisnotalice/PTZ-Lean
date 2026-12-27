import Caloric.ActualJWInversionExitLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Genuine same-path point exclusion in bounded planar domains,
via the actual smaller annulus exit law. The explicit local annular
log equality is supplied by the separate analytic bounded harmonic
exit theorem; no point-polar conclusion is a premise. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real
set_option maxHeartbeats 1400000

def jwSpatialAnnulus (r R:ℝ):Set (Spatial 2):=
  ball (0:Spatial 2) R\closedBall 0 r

theorem jwSpatialAnnulus_open (r R:ℝ):IsOpen (jwSpatialAnnulus r R):=
  isOpen_ball.sdiff isClosed_closedBall

/-- On every original finite exit at zero, the same path hit the
inner circle of a surrounding annulus before it could reach the
outer circle. No probabilistic independence or recurrence needed. -/
theorem jw_harmonic_point_le_inner_annulus {D:Set (Spatial 2)}
    (hD:IsOpen D){x:Spatial 2}(hx:x∈D){r R:ℝ}(hr:0<r)
    (hrx:r<‖x‖)(hxR:‖x‖<R)(hDR:D⊆ball 0 R):
    harmonicMeasure D x {0}≤
      harmonicMeasure (jwSpatialAnnulus r R) x (closedBall 0 r):=by
  let A:=jwSpatialAnnulus r R
  have hA:IsOpen A:=jwSpatialAnnulus_open r R
  rw [harmonicMeasure_apply hD x (measurableSet_singleton (0:Spatial 2)),
      harmonicMeasure_apply hA x isClosed_closedBall.measurableSet]
  apply measure_mono
  rintro p ⟨hp0,hfin⟩
  have hP:harmonicExitPoint D x p=0:=hp0
  let τ:ℝ≥0:=(harmonicExitTime D x p).toNNReal
  have hOut:trajectory .forward (harmonicPole x) p τ∉harmonicCylinder A:=by
    change harmonicExitPoint D x p∉A
    rw [hP]
    exact fun h=>h.2 (mem_closedBall_self hr.le)
  have hLe:harmonicExitTime A x p≤harmonicExitTime D x p:=
    (exitTime_le_of_outside_at (harmonicCylinder_open hA) (harmonicPole x) p τ hOut).trans_eq
      (ENNReal.coe_toNNReal hfin)
  have hAF:harmonicExitTime A x p≠∞:=ne_top_of_le_ne_top hfin hLe
  have hOutA:=harmonic_exit_outside hA hAF
  have hIn:harmonicExitPoint A x p∈ball 0 R:=by
    rcases lt_or_eq_of_le hLe with hlt|he
    · apply hDR
      rw [harmonicExitPoint_formula]
      apply harmonic_before_exit hD
      rwa [ENNReal.coe_toNNReal hAF]
    · rw [harmonicExitPoint_formula,he,←harmonicExitPoint_formula,hP]
      exact mem_ball_self ((norm_nonneg _).trans_lt hxR)
  have hInner:harmonicExitPoint A x p∈closedBall 0 r:=by
    by_contra hn
    exact hOutA ⟨hIn,hn⟩
  exact ⟨hInner,hAF⟩

/-- For a nonzero true pole in a bounded domain, the actual point
mass is zero, once the separately proved literal logarithmic
annulus identity is provided. This feeds the chart-hole limit. -/
theorem jw_bounded_point_polar_of_annulus {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D){x:Spatial 2}(hx:x∈D)(hx0:x≠0)
    (hAnn:∀ r R : ℝ, 0 < r → r < ‖x‖ → ‖x‖ < R →
      harmonicMeasure (jwSpatialAnnulus r R) x (closedBall 0 r)=
        ENNReal.ofReal (Real.log (R/‖x‖)/Real.log (R/r))):
    harmonicMeasure D x {0}=0:=by
  obtain ⟨R,hR,hRD⟩:=hB.subset_ball_lt (‖x‖) (0:Spatial 2)
  let u:ℝ:=‖x‖
  have hu:0<u:=norm_pos_iff.mpr hx0
  have hC:0<Real.log (R/u):=Real.log_pos ((lt_div_iff₀ hu).2 (by simpa using hR))
  let c:=Real.log (R/u)
  let r(k:ℕ):ℝ:=u*Real.exp (-((k:ℝ)+1))
  have hr(k:ℕ):0<r k:=mul_pos hu (Real.exp_pos _)
  have hrU(k:ℕ):r k<u:=by
    unfold r
    have hT:Real.exp (-((k:ℝ)+1))<1:=Real.exp_lt_one_iff.mpr (by have hk:0≤(k:ℝ):=Nat.cast_nonneg _;linarith)
    exact (mul_lt_mul_of_pos_left hT hu).trans_eq (mul_one _)
  have hDen(k:ℕ):Real.log (R/r k)=c+((k:ℝ)+1):=by
    unfold r c
    rw [div_mul_eq_div_div,Real.log_div (div_ne_zero (by linarith) hu.ne') (Real.exp_ne_zero _),
      Real.log_exp]
    ring
  have hL(k:ℕ):harmonicMeasure D x {0}≤ENNReal.ofReal (c/(c+((k:ℝ)+1))):=by
    have H:=jw_harmonic_point_le_inner_annulus hD hx (hr k) (hrU k) hR hRD
    rw [hAnn _ _ (hr k) (hrU k) hR,hDen k] at H
    exact H
  have ht:Tendsto (fun k:ℕ=>c/(c+((k:ℝ)+1))) atTop (𝓝 0):=by
    have hTop:Tendsto (fun k:ℕ=>c+((k:ℝ)+1)) atTop atTop:=by
      apply tendsto_atTop_mono (fun k:ℕ=>?_) (tendsto_natCast_atTop_atTop (R:=ℝ))
      change (k:ℝ)≤c+((k:ℝ)+1)
      have hc:0<c:=hC
      linarith
    exact hTop.inv_tendsto_atTop.const_mul c |> fun H=>by simpa [div_eq_mul_inv] using H
  have he:Tendsto (fun k:ℕ=>ENNReal.ofReal (c/(c+((k:ℝ)+1)))) atTop (𝓝 0):=
    by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds he hL) zero_le

end Caloric.Actual
