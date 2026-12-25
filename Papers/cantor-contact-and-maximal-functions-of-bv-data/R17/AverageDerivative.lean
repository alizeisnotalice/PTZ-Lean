import R17.BallBands
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace R17
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

def unitAvgDerivative (g : X d→ℝ) (c : X d) (r : ℝ) : X d →L[ℝ] ℝ :=
  ((volume (ball (0:X d) 1)).toReal)⁻¹ •
    ∫ u in ball (0:X d) 1,fderiv ℝ g (c+r • u) ∂volume

theorem contDiff_derivative_bounded {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g) :
    ∃ B:ℝ,0≤B ∧ ∀ x,‖fderiv ℝ g x‖≤B := by
  obtain ⟨B,hB⟩ := (hS.fderiv (𝕜:=ℝ)).exists_bound_of_continuous
    (hg.continuous_fderiv (by norm_num))
  exact ⟨max B 0,le_max_right _ _,fun x=>(hB x).trans (le_max_left _ _)⟩

lemma derivative_avg_integrable {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c:X d) (r:ℝ) :
    IntegrableOn (fun u=>fderiv ℝ g (c+r • u)) (ball 0 1) volume :=
  (((hg.continuous_fderiv (by norm_num)).comp
      (show Continuous (fun u:X d=>c+r • u) by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

/-- Actual derivative of the rescaled moving-center average, from the
genuine Bochner integral differentiation theorem. -/
theorem unitAvg_hasFDerivAt {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (c:X d) (r:ℝ) :
    HasFDerivAt (fun x=>unitAvg g x r) (unitAvgDerivative g c r) c := by
  have hgC := hg.continuous
  obtain ⟨B,hB,hbound⟩ := contDiff_derivative_bounded hg hS
  let μ:Measure (X d):=volume.restrict (ball 0 1)
  let F:X d→X d→ℝ:=fun x u=>g (x+r • u)
  let F':X d→X d→(X d→L[ℝ]ℝ):=fun x u=>fderiv ℝ g (x+r • u)
  have hder : ∀ x u, HasFDerivAt (fun z=>F z u) (F' x u) x := by
    intro x u
    have h := (hg.differentiable (by norm_num) (x+r • u)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (r • u))
    simpa [F,F',ContinuousLinearMap.comp_id] using h
  have H : HasFDerivAt (fun x=>∫u,F x u ∂μ) (∫u,F' c u ∂μ) c := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ)
      (F':=F') (ε:=1) (bound:=fun _=>B) one_pos
    · exact Eventually.of_forall fun x=> (show Continuous (F x) by
        dsimp [F];fun_prop).aestronglyMeasurable
    · exact ((show Continuous (F c) by dsimp [F];fun_prop).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    · exact (show Continuous (F' c) by
        dsimp [F']
        exact (hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun u x _=> hbound _
    · exact integrableOn_const measure_ball_lt_top.ne
    · exact Eventually.of_forall fun u x _=> hder x u
  have H' := H.const_smul ((volume (ball (0:X d) 1)).toReal)⁻¹
  convert H' using 1
  · funext x
    simp only [unitAvg,R136.ballAvg,F,μ,div_eq_inv_mul,smul_eq_mul]

theorem unitAvgDerivative_apply {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c:X d) (r:ℝ) (v:X d) :
    unitAvgDerivative g c r v =
      (volume (ball (0:X d) 1)).toReal⁻¹ * ∫ u in ball (0:X d) 1,
        fderiv ℝ g (c+r • u) v ∂volume := by
  rw [unitAvgDerivative]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply (derivative_avg_integrable hg c r)]

theorem continuous_unitAvgDerivative {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (r:ℝ) :
    Continuous (fun c=>unitAvgDerivative g c r) := by
  unfold unitAvgDerivative
  have hSet : ball (0:X d) 1=ᵐ[(volume:Measure (X d))] closedBall 0 1 :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have he : (fun c:X d=>∫ u in ball (0:X d) 1,fderiv ℝ g (c+r • u) ∂volume) =
      fun c:X d=>∫ u in closedBall (0:X d) 1,fderiv ℝ g (c+r • u) ∂volume := by
    funext c
    exact setIntegral_congr_set hSet
  have H : Continuous (fun c:X d=>∫ u in closedBall (0:X d) 1,fderiv ℝ g (c+r • u) ∂volume) := by
    apply continuous_parametric_integral_of_continuous (μ:=(volume:Measure (X d)))
      (f:=fun c:X d=>fun u:X d=>fderiv ℝ g (c+r • u)) _ (isCompact_closedBall _ _)
    dsimp [Function.uncurry]
    exact (hg.continuous_fderiv (by norm_num)).comp (by fun_prop)
  rw [←he] at H
  exact continuous_const.smul H

/-- Actual fundamental-theorem identity along every chosen center velocity;
the integrand is the literal mean directional derivative, not a law/model. -/
theorem unitAvg_move_FTC {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g)
    (c v:X d) (r t:ℝ) :
    unitAvg g (c+t • v) r-unitAvg g c r =
      intervalIntegral (fun l : ℝ=>unitAvgDerivative g (c+l • v) r v) 0 t volume := by
  let F:ℝ→ℝ:=fun l=>unitAvg g (c+l • v) r
  let F':ℝ→ℝ:=fun l=>unitAvgDerivative g (c+l • v) r v
  have hd : ∀ l,HasDerivAt F (F' l) l := by
    intro l
    have hp : HasDerivAt (fun z:ℝ=>c+z • v) v l := by
      have hs := (hasDerivAt_id l).smul_const v
      simpa using hs.const_add c
    exact (unitAvg_hasFDerivAt hg hS (c+l • v) r).comp_hasDerivAt l hp
  have hc : Continuous F' := by
    dsimp [F']
    exact ((continuous_unitAvgDerivative hg r).comp (by fun_prop)).clm_apply continuous_const
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>hd x) (hc.intervalIntegrable 0 t)
  simpa [F,F'] using H.symm

end
end R17
