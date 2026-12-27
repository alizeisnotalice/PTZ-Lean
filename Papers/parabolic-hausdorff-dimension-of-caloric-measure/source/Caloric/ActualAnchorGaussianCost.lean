import Caloric.ActualAnchorDefectReturn
import Mathlib.MeasureTheory.Function.L2Space

/-! Draft unconditional free Gaussian displacement cost for the
five-scale trial. A simple square inequality gives the coefficient
4 without numerical quadrature or a presumed return distribution. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

theorem actual_displacement_measurable (x : Spatial 1) (s : ℝ≥0) :
    Measurable (fun p : SpatialPath 1=>|(physicalPos x s p) 0-x 0|) := by
  unfold physicalPos
  have h : Measurable (fun p : SpatialPath 1=>p s 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp (ContinuousMap.measurable_eval s)
  have he : (fun p : SpatialPath 1=>|(x+√(2:ℝ) • p s) 0-x 0|)=
      (fun p : SpatialPath 1=>|√(2:ℝ)*p s 0|) := by
    funext p
    simp
  rw [he]
  exact continuous_abs.measurable.comp (measurable_const.mul h)

theorem actual_displacement_integral (x : Spatial 1) (s : ℝ≥0) :
    (∫ p,|(physicalPos x s p) 0-x 0| ∂wienerMeasure 1)=
      ∫ u,|u| ∂gaussianReal 0 (2*s) := by
  let F (p : SpatialPath 1) := 0+√(2:ℝ)*p s 0
  have hF : Measurable F := measurable_const.add (measurable_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp (ContinuousMap.measurable_eval s)))
  rw [←actual_wiener_coordinate_law (wienerLaw_actual 1) (0:Fin 1) 0 s,
    integral_map hF.aemeasurable continuous_abs.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun p=>by simp [physicalPos,F]

theorem actual_displacement_integrable (x : Spatial 1) (s : ℝ≥0) :
    Integrable (fun p=>|(physicalPos x s p) 0-x 0|) (wienerMeasure 1) := by
  let F (p : SpatialPath 1) := 0+√(2:ℝ)*p s 0
  have hF : Measurable F := measurable_const.add (measurable_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp (ContinuousMap.measurable_eval s)))
  have hLp : MemLp (fun u : ℝ=>u) 1 (gaussianReal 0 (2*s)) := memLp_id_gaussianReal 1
  have hI : Integrable (fun u : ℝ=>|u|) (gaussianReal 0 (2*s)) := by
    simpa [Real.norm_eq_abs] using (hLp.integrable le_rfl).norm
  rw [←actual_wiener_coordinate_law (wienerLaw_actual 1) (0:Fin 1) 0 s] at hI
  have hM := (integrable_map_measure continuous_abs.measurable.aestronglyMeasurable hF.aemeasurable).1 hI
  exact hM.congr (ae_of_all _ fun p=>by simp [physicalPos,F])

theorem actual_anchor_displacement_cost {a : ℝ≥0} (ha : 0<a) (x : Spatial 1) :
    (∫ p,|(physicalPos x (5*a) p) 0-x 0| ∂wienerMeasure 1)≤4*√(a:ℝ) := by
  let L := √(a:ℝ)
  let μ := gaussianReal 0 (2*(5*a))
  have hL : 0<L := Real.sqrt_pos.2 ha
  have hL2 : L^2=(a:ℝ) := Real.sq_sqrt a.coe_nonneg
  have hMem : MemLp (fun u : ℝ=>u) 2 μ := memLp_id_gaussianReal 2
  have hSq : (∫ u : ℝ,u^2 ∂μ)=10*(a:ℝ) := by
    have h := variance_fun_id_gaussianReal (μ:=0) (v:=2*(5*a))
    change variance (fun u : ℝ=>u) μ=_ at h
    rw [variance_eq_sub hMem] at h
    simp only [Pi.pow_apply,integral_id_gaussianReal,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,
      NNReal.coe_mul,NNReal.coe_ofNat] at h
    change (∫ u : ℝ,u^2 ∂μ)-(∫u : ℝ,u ∂μ)^2=2*(5*(a:ℝ)) at h
    have hm : (∫ u : ℝ,u ∂μ)=0 := integral_id_gaussianReal
    rw [hm] at h
    linarith
  have hLp : MemLp (fun u : ℝ=>u) 1 μ := memLp_id_gaussianReal 1
  have hAbs : Integrable (fun u : ℝ=>|u|) μ := by
    simpa [Real.norm_eq_abs] using (hLp.integrable le_rfl).norm
  have hX : ∀u : ℝ,|u|≤2*L+u^2/(8*L) := by
    intro u
    have h : (|u|-4*L)^2≥0 := sq_nonneg _
    rw [show (|u|-4*L)^2=u^2-8*L*|u|+16*L^2 by rw [sub_pow_two,sq_abs];ring] at h
    have hh : |u|-2*L≤u^2/(8*L) := (le_div_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  have hI : Integrable (fun u : ℝ=>2*L+u^2/(8*L)) μ :=
    (integrable_const _).add (hMem.integrable_sq.div_const _)
  rw [actual_displacement_integral x]
  change (∫u : ℝ,|u| ∂μ)≤4*L
  apply (integral_mono hAbs hI hX).trans
  have hR : (∫ u : ℝ,2*L+u^2/(8*L) ∂μ)=2*L+10*(a:ℝ)/(8*L) := by
    rw [integral_add (integrable_const _) (hMem.integrable_sq.div_const _),
      MeasureTheory.integral_div,hSq]
    simp
  rw [hR,←hL2]
  field_simp [hL.ne']
  nlinarith

end Caloric.Actual
