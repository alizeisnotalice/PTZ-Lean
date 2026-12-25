import R466.ActualSubmean
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleAverage
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- Normalized product area will always be represented by actual planar Haar measure. -/
def bergmanMeasure (d:ℕ):Measure (Fin d→ℂ):=Measure.pi (fun _=>areaMeasure)

theorem disk_area_pos (x:ℂ) (r:ℝ) (hr:0<r):areaMeasure (closedBall x r)≠0:=by
  rw [area_volume x r hr.le]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hr)

theorem disk_area_fin (x:ℂ) (r:ℝ) (hr:0<r):areaMeasure (closedBall x r)≠∞:=by
  rw [area_volume x r hr.le]
  exact ENNReal.ofReal_ne_top

theorem torus_angular_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g:ℂ→E) (r:ℝ):
    (∫ t in Ioo (-Real.pi) Real.pi,g (circleMap 0 r t)) =
      (2*Real.pi) • (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ)) := by
  let G:ℝ→E:=fun t=>g (circleMap 0 r t)
  have ha:(-Real.pi)≤Real.pi:=by linarith [Real.pi_pos]
  have hb:(-1/2:ℝ)≤(-1/2)+1:=by norm_num
  have H:=AddCircle.integral_preimage 1 (E:=E) (-1/2) (fun ξ:Torus1=>g ((↑r:ℂ)*circlePoint ξ))
  simp only [radial_circlePoint_coe] at H
  have H': (∫ t in (-1/2:ℝ)..(-1/2)+1,G (2*Real.pi*t)) =
      (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ)):=by
    rw [intervalIntegral.integral_of_le hb]
    exact H
  rw [intervalIntegral.integral_comp_mul_left G (by positivity : (2*Real.pi)≠0)] at H'
  have he1:2*Real.pi*(-1/2) = -Real.pi:=by ring
  have he2:2*Real.pi*((-1/2)+1)=Real.pi:=by ring
  rw [he1,he2,intervalIntegral.integral_of_le ha] at H'
  rw [restrict_Ioo_eq_restrict_Ioc,←H',smul_smul,mul_inv_cancel₀ (by positivity : (2*Real.pi)≠0),one_smul]

/-- Actual disk polar integration, with normalized area and normalized angular Haar measure. -/
theorem disk_polar_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g:ℂ→E) (R:ℝ) (hR:0<R) (hg:ContinuousOn g (closedBall 0 R)):
    (∫ w in closedBall 0 R,g w ∂areaMeasure)=
      ∫ r in Ioo 0 R,(2*r) • (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ)) := by
  let F:ℂ→E:=(closedBall (0:ℂ) R).indicator g
  have h1:∫ w in closedBall (0:ℂ) R,g w ∂areaMeasure =
      (1/Real.pi) • (∫ w,F w ∂volume):=by
    rw [←integral_indicator measurableSet_closedBall,areaMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  rw [h1,←Complex.integral_comp_polarCoord_symm F]
  change (1/Real.pi) • (∫ p in Complex.polarCoord.target,p.1 • F (Complex.polarCoord.symm p)) = _
  rw [Complex.polarCoord_target]
  have H:(∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • F (Complex.polarCoord.symm p))=
      ∫ p in Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,p.1 • g (circleMap 0 p.1 p.2):=by
    rw [←integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ←integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    apply integral_congr_ae
    filter_upwards with p
    have he:Complex.polarCoord.symm p =circleMap 0 p.1 p.2:=by
      rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
      push_cast
      ring
    by_cases hp:p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    · have hp0:0<p.1:=hp.1
      rw [indicator_of_mem hp]
      by_cases h:p.1≤R
      · rw [indicator_of_mem (show p∈Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from ⟨⟨hp.1,h⟩,hp.2⟩)]
        unfold F
        rw [indicator_of_mem (by
          change dist (Complex.polarCoord.symm p) 0≤R
          rw [dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hp0]
          exact h),he]
      · rw [indicator_of_notMem (show p∉Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from fun hh=>h hh.1.2)]
        unfold F
        rw [indicator_of_notMem (by
          intro H
          change dist (Complex.polarCoord.symm p) 0≤R at H
          rw [dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hp0] at H
          exact h H),smul_zero]
    · rw [indicator_of_notMem hp,indicator_of_notMem (fun h=>hp ⟨h.1.1,h.2⟩)]
  rw [H,Measure.volume_eq_prod,←Measure.prod_restrict]
  have hi:Integrable (fun p:ℝ×ℝ=>p.1 • g (circleMap 0 p.1 p.2))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set (t:=Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi)
    · apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      apply continuous_fst.continuousOn.smul
      apply hg.comp ?_ ?_
      · exact ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))) : Continuous
          (fun p:ℝ×ℝ=>(0:ℂ)+↑p.1*Complex.exp (↑p.2*I))).continuousOn
      · intro p hp
        simp only [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hp.1.1]
        exact hp.1.2
    · exact prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  rw [integral_prod _ hi,←integral_smul]
  rw [←restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards with r
  rw [integral_smul,torus_angular_integral,smul_smul,smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring
end
end R466
