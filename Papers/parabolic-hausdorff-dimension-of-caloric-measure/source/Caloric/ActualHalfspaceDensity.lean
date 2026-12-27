import Caloric.ActualCoordinateHeatLift
import Caloric.ActualRayReturn

/-! Exact normal ray × transverse Gaussian law for the half-space
benchmark stated immediately after Theorem 1. The ray distribution
and genuine independent Gaussian heat lift are previously verified.
This module states their combined elapsed-time and tangential
coordinate law for both clocks. Source-only until elaboration. -/

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

theorem ray_exitTime_clock_eq {n:ℕ}(i:Fin n)(b:ℝ)(z:SpaceTime n)(p:SpatialPath n)(c:Clock):
    exitTime c (rayDomain i b) z p=exitTime .forward (rayDomain i b) z p:=by
  unfold exitTime
  congr 1

def halfspaceElapsed {n:ℕ}(z:SpaceTime n):ℝ:=|timeValue z.2|

theorem halfspaceElapsed_measurable {n:ℕ}:Measurable (@halfspaceElapsed n):=
  continuous_abs.measurable.comp (continuous_timeValue.measurable.comp measurable_snd)

theorem actual_halfspace_elapsed_marginal {n:ℕ}(P:Measure (SpatialPath n))
    (i:Fin n)(b:ℝ)(c:Clock):
    Measure.map (@halfspaceElapsed n) (caloricMeasure P c (rayDomain i b) (rayPole n))=
      rayHitTimeLaw P i b:=by
  unfold caloricMeasure rayHitTimeLaw
  rw [Measure.map_map halfspaceElapsed_measurable (exitPoint_measurable (rayDomain_open i b) (rayPole n))]
  have hFin:finiteExitSet c (rayDomain i b) (rayPole n)=
      finiteExitSet .forward (rayDomain i b) (rayPole n):=by
    ext p
    simp only [finiteExitSet,mem_setOf_eq,ray_exitTime_clock_eq]
  rw [hFin]
  congr 1
  funext p
  unfold halfspaceElapsed exitPoint trajectory
  rw [ray_exitTime_clock_eq]
  cases c <;> simp [rayPole,clockTime,ENNReal.coe_toNNReal_eq_toReal,ray_exitTime_clock_eq]

def halfspaceReport {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1)):ℝ×Spatial n:=
  (halfspaceElapsed z,actualCoordinateDrop i z.1)

theorem halfspaceReport_measurable {n:ℕ}(i:Fin (n+1)):Measurable (halfspaceReport i):=
  halfspaceElapsed_measurable.prodMk ((actualCoordinateDrop_continuous i).measurable.comp measurable_fst)

theorem actualCoordinateDrop_zero {n:ℕ}(i:Fin (n+1)):
    actualCoordinateDrop i (0:Spatial (n+1))=0:=by
  ext j
  simp [actualCoordinateDrop]

theorem actualCoordinateProject_rayPole {n:ℕ}(i:Fin (n+1)):
    actualCoordinateProject i (rayPole (n+1))=rayPole 1:=by
  apply Prod.ext
  · ext j
    have : j=0:=Subsingleton.elim _ _
    subst j
    simp [actualCoordinateProject,rayPole,renewalScalarPoint_coordinate]
  · rfl

theorem actualCoordinate_rayDomain {n:ℕ}(i:Fin (n+1))(b:ℝ):
    actualCoordinateProject i ⁻¹' rayDomain (0:Fin 1) b=rayDomain i b:=by
  ext z
  simp [rayDomain,actualCoordinateProject,renewalScalarPoint_coordinate]

theorem actual_halfspace_density_test {n:ℕ}(i:Fin (n+1)){b:ℝ}(hb:0<b)(c:Clock)
    {H:ℝ×Spatial n→ℝ≥0∞}(hH:Measurable H):
    (∫⁻z,H (halfspaceReport i z)∂caloricMeasure (wienerMeasure (n+1)) c
      (rayDomain i b) (rayPole (n+1)))=
    ∫⁻u,∫⁻y, H (u,y)*ENNReal.ofReal (rayDensity b u*heatKernel y u) ∂volume ∂volume:=by
  let Ω:=rayDomain (0:Fin 1) b
  let z:=rayPole (n+1)
  let ν:=caloricMeasure (wienerMeasure 1) c Ω (rayPole 1)
  let m:=actualCoordinateMerge i
  have hm:Measurable m:=(actualCoordinateMerge_continuous i).measurable
  have hz:actualCoordinateProject i z∈Ω:=by
    rw [actualCoordinateProject_rayPole]
    exact rayPole_mem _ hb
  have hLift:=actualCoordinateHeatLift_eq_caloric i c (rayDomain_open (0:Fin 1) b) hz
  rw [actualCoordinateProject_rayPole,actualCoordinate_rayDomain] at hLift
  change actualCoordinateHeatLift i z ν=
    caloricMeasure (wienerMeasure (n+1)) c (rayDomain i b) (rayPole (n+1)) at hLift
  rw [←hLift,actualCoordinateHeatLift]
  have hR:Measurable (fun w:SpaceTime (n+1)=>H (halfspaceReport i w)):=hH.comp (halfspaceReport_measurable i)
  rw [lintegral_map hR (actualCoordinateMerge_continuous i).measurable]
  have hRM:Measurable (fun w:SpaceTime 1×Spatial n=>H (halfspaceReport i (m w))):=hR.comp hm
  rw [lintegral_withDensity_eq_lintegral_mul _ (actualCoordinateHeatWeight_measurable i z) hRM]
  let F:ℝ×Spatial n→ℝ≥0∞:=fun u=>ENNReal.ofReal (heatKernel u.2 u.1)*H u
  have hF:Measurable F:=
    (ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp (measurable_snd.prodMk measurable_fst))).mul hH
  have hInt:Measurable (fun u:ℝ=>∫⁻y:Spatial n,F (u,y)∂volume):=
    Measurable.lintegral_prod_right hF
  have hEq : (fun w:SpaceTime 1×Spatial n=>actualCoordinateHeatWeight i z w*H (halfspaceReport i (m w))) =
      fun w=>F (halfspaceElapsed w.1,w.2):=by
    funext w
    unfold actualCoordinateHeatWeight F halfspaceReport halfspaceElapsed
    rw [actualCoordinateDrop_merge]
    simp [z,rayPole,actualCoordinateDrop_zero,m,actualCoordinateMerge]
  change (∫⁻w,actualCoordinateHeatWeight i z w*H (halfspaceReport i (m w))∂ν.prod volume)=_
  have hFM:Measurable (fun w:SpaceTime 1×Spatial n=>F (halfspaceElapsed w.1,w.2)):=
    hF.comp ((halfspaceElapsed_measurable.comp measurable_fst).prodMk measurable_snd)
  rw [hEq,lintegral_prod _ hFM.aemeasurable]
  rw [←lintegral_map hInt halfspaceElapsed_measurable,
    actual_halfspace_elapsed_marginal,actual_ray_hitting_density (wienerLaw_actual 1) _ hb]
  have hDen:Measurable (fun t=>ENNReal.ofReal (rayDensity b t)):=
    ENNReal.measurable_ofReal.comp (rayDensity_measurable b)
  rw [lintegral_withDensity_eq_lintegral_mul _ hDen hInt]
  apply lintegral_congr
  intro u
  change ENNReal.ofReal (rayDensity b u)*(∫⁻y:Spatial n,F (u,y)∂volume)=_
  have hFU:Measurable (fun y:Spatial n=>F (u,y)):=hF.comp (measurable_const.prodMk measurable_id)
  rw [←lintegral_const_mul _ hFU]
  apply lintegral_congr
  intro y
  unfold F
  rw [ENNReal.ofReal_mul (rayDensity_nonneg hb.le u)]
  ac_rfl

/-- Genuine joint exit measure on elapsed time and transverse position.
The ray in the positive normal direction is just a translated
half-space of starting height b. -/
theorem actual_halfspace_density {n:ℕ}(i:Fin (n+1)){b:ℝ}(hb:0<b)(c:Clock):
    Measure.map (halfspaceReport i)
      (caloricMeasure (wienerMeasure (n+1)) c (rayDomain i b) (rayPole (n+1)))=
    ((volume:Measure ℝ).prod (volume:Measure (Spatial n))).withDensity
      (fun w=>ENNReal.ofReal (rayDensity b w.1*heatKernel w.2 w.1)):=by
  let D:ℝ×Spatial n→ℝ≥0∞:=fun w=>ENNReal.ofReal (rayDensity b w.1*heatKernel w.2 w.1)
  have hD:Measurable D:=ENNReal.measurable_ofReal.comp
    (((rayDensity_measurable b).comp measurable_fst).mul
      (heatKernel_measurable.comp (measurable_snd.prodMk measurable_fst)))
  apply Measure.ext
  intro E hE
  let F:ℝ×Spatial n→ℝ≥0∞:=E.indicator (fun _=>1)
  have hF:Measurable F:=measurable_const.indicator hE
  rw [←lintegral_indicator_one hE]
  change (∫⁻w,F w∂Measure.map (halfspaceReport i)
    (caloricMeasure (wienerMeasure (n+1)) c (rayDomain i b) (rayPole (n+1))))=
    ((volume:Measure ℝ).prod (volume:Measure (Spatial n))).withDensity D E
  rw [lintegral_map hF (halfspaceReport_measurable i), actual_halfspace_density_test i hb c hF]
  rw [←lintegral_indicator_one hE]
  change _=∫⁻w,F w∂((volume:Measure ℝ).prod (volume:Measure (Spatial n))).withDensity D
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF,lintegral_prod _ (hD.mul hF).aemeasurable]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro y
  simp [D,Pi.mul_apply,mul_comm]

/-- Translation of the normal height does not change the finite
exit time: both events are literally the same path event. -/
theorem actual_halfspaceHeight_exitTime {n:ℕ}(i:Fin (n+1))(b:ℝ)(c:Clock)
    (z:SpaceTime (n+1))(p:SpatialPath (n+1)):
    exitTime c (rayDomain i (z.1 i+b)) z p=
      exitTime c (rayDomain i b) (rayPole (n+1)) p:=by
  have hh:hitTimes c (rayDomain i (z.1 i+b)) z p=
      hitTimes c (rayDomain i b) (rayPole (n+1)) p:=by
    ext t
    change ¬(trajectory c z p t).1 i < z.1 i+b ↔
      ¬(trajectory c (rayPole (n+1)) p t).1 i < b
    simp [trajectory,rayPole]
  unfold exitTime
  rw [hh]

def halfspaceReportAt {n:ℕ}(i:Fin (n+1))(z w:SpaceTime (n+1)):ℝ×Spatial n:=
  (|timeValue w.2-timeValue z.2|,actualCoordinateDrop i w.1)

theorem halfspaceReportAt_measurable {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1)):
    Measurable (halfspaceReportAt i z):=
  (continuous_abs.measurable.comp ((continuous_timeValue.measurable.comp measurable_snd).sub measurable_const)).prodMk
    ((actualCoordinateDrop_continuous i).measurable.comp measurable_fst)

theorem actualCoordinateDrop_add {n:ℕ}(i:Fin (n+1))(x y:Spatial (n+1)):
    actualCoordinateDrop i (x+y)=actualCoordinateDrop i x+actualCoordinateDrop i y:=by
  ext j
  rfl

theorem actual_halfspaceReportAt_exitPoint {n:ℕ}(i:Fin (n+1))(b:ℝ)(c:Clock)
    (z:SpaceTime (n+1))(p:SpatialPath (n+1)):
    halfspaceReportAt i z (exitPoint c (rayDomain i (z.1 i+b)) z p)=
      let w:=halfspaceReport i (exitPoint c (rayDomain i b) (rayPole (n+1)) p)
      (w.1,w.2+actualCoordinateDrop i z.1):=by
  unfold exitPoint
  rw [actual_halfspaceHeight_exitTime]
  apply Prod.ext
  · simp only [halfspaceReportAt,halfspaceReport,halfspaceElapsed,trajectory,
      timeValue_make,rayPole]
    cases c <;> simp [clockTime] <;> congr 1 <;> ring
  · simp only [halfspaceReportAt,halfspaceReport,trajectory,rayPole,
      zero_add,actualCoordinateDrop_add]
    exact add_comm _ _

/-- Arbitrary physical pole, arbitrary positive height, both clocks.
The tangential coordinate y is not shifted in this formula: the
Gaussian factor contains y−X′ as in the original source. -/
theorem actual_halfspace_density_at_pole_test {n:ℕ}(i:Fin (n+1)){b:ℝ}(hb:0<b)(c:Clock)
    (z:SpaceTime (n+1)){H:ℝ×Spatial n→ℝ≥0∞}(hH:Measurable H):
    (∫⁻w,H (halfspaceReportAt i z w)∂caloricMeasure (wienerMeasure (n+1)) c
      (rayDomain i (z.1 i+b)) z)=
      ∫⁻u,∫⁻y,H (u,y)*ENNReal.ofReal (rayDensity b u*heatKernel (y-actualCoordinateDrop i z.1) u)
        ∂volume ∂volume:=by
  let a:=actualCoordinateDrop i z.1
  let H₀:ℝ×Spatial n→ℝ≥0∞:=fun w=>H (w.1,w.2+a)
  have hH₀:Measurable H₀:=hH.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  have hFin:finiteExitSet c (rayDomain i (z.1 i+b)) z=
      finiteExitSet c (rayDomain i b) (rayPole (n+1)):=by
    ext p
    simp only [finiteExitSet,mem_setOf_eq,actual_halfspaceHeight_exitTime]
  have hLaw:(∫⁻w,H (halfspaceReportAt i z w)∂caloricMeasure (wienerMeasure (n+1)) c
      (rayDomain i (z.1 i+b)) z)=
      ∫⁻w,H₀ (halfspaceReport i w)∂caloricMeasure (wienerMeasure (n+1)) c
        (rayDomain i b) (rayPole (n+1)):=by
    unfold caloricMeasure
    have hR:Measurable (fun w:SpaceTime (n+1)=>H (halfspaceReportAt i z w)):=hH.comp (halfspaceReportAt_measurable i z)
    have hR₀:Measurable (fun w:SpaceTime (n+1)=>H₀ (halfspaceReport i w)):=hH₀.comp (halfspaceReport_measurable i)
    rw [lintegral_map hR (exitPoint_measurable (rayDomain_open i _) z),
      lintegral_map hR₀ (exitPoint_measurable (rayDomain_open i _) _),hFin]
    apply lintegral_congr
    intro p
    rw [actual_halfspaceReportAt_exitPoint]
  rw [hLaw,actual_halfspace_density_test i hb c hH₀]
  apply lintegral_congr
  intro u
  let F:Spatial n→ℝ≥0∞:=fun y=>H (u,y)*ENNReal.ofReal (rayDensity b u*heatKernel (y-a) u)
  have hTrans:(∫⁻y:Spatial n,F (y+a)∂volume)=∫⁻y,F y∂volume:=
    lintegral_add_right_eq_self F a
  simpa [F,H₀,a] using hTrans

theorem actual_halfspace_density_strict_pos {n:ℕ}{b u:ℝ}(hb:0<b)(hu:0<u)(y:Spatial n):
    0<rayDensity b u*heatKernel y u:=by
  apply mul_pos _ (heatKernel_pos _ hu)
  simp only [rayDensity,if_pos hu]
  positivity

/-- The exact displayed expression in the manuscript, with n+1
spatial dimensions and the origin as tangential starting point. -/
theorem actual_halfspace_density_formula {n:ℕ}{b u:ℝ}(hb:0<b)(hu:0<u)(y:Spatial n):
    rayDensity b u*heatKernel y u=
      b*(4*π)^(-((n+1:ℕ):ℝ)/2)*u^(-((n+3:ℕ):ℝ)/2)*
        exp (-(b^2+‖y‖^2)/(4*u)):=by
  have hπ : 0<4*π:=by positivity
  have hs:√(4*π*u^3)=(4*π)^(1/2:ℝ)*u^(3/2:ℝ):=by
    rw [Real.sqrt_eq_rpow,Real.mul_rpow hπ.le (pow_nonneg hu.le _),←Real.rpow_natCast_mul hu.le]
    norm_num
  have hinv:((4*π)^(1/2:ℝ)*u^(3/2:ℝ))⁻¹=(4*π)^(-(1/2:ℝ))*u^(-(3/2:ℝ)):=by
    rw [Real.rpow_neg hπ.le,Real.rpow_neg hu.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hπ _),ne_of_gt (Real.rpow_pos_of_pos hu _)]
  rw [rayDensity,heatKernel,if_pos hu,if_pos hu,hs,div_eq_mul_inv,hinv,
    Real.mul_rpow hπ.le hu.le]
  calc
    _=b*(((4*π)^(-(1/2:ℝ)))*((4*π)^(-(n:ℝ)/2)))*
      (u^(-(3/2:ℝ))*u^(-(n:ℝ)/2))*
      (exp (-b^2/(4*u))*exp (-‖y‖^2/(4*u))) := by ring
    _=_:=by
      rw [←Real.rpow_add hπ,←Real.rpow_add hu,←Real.exp_add]
      push_cast
      congr 2 <;> ring

end Caloric.Actual
