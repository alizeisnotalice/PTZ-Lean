import R136.BoxStepFace
import R136.StepOscillation
import R136.BVBadOscillationDensity
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Actual locally W^{1,1} function with globally integrable weak gradient,
represented by the genuine distributional integration by parts identity. -/
def ActualW11LocalGlobalGradient {d:ℕ} (u:BVSpace d→ℝ):Prop:=
  LocallyIntegrable u volume ∧ ∃ F:BVSpace d→BVSpace d,Integrable F volume ∧
    ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v

lemma actualW11_has_ac_polar {d:ℕ} {u:BVSpace d→ℝ} (h:ActualW11LocalGlobalGradient u):
    ∃ K:PolarGradient univ u,K.mass≪volume:=by
  obtain ⟨hu,F,hF,hIBP⟩:=h
  let H:=hF.1.mk F
  have hHm:Measurable H:=hF.1.stronglyMeasurable_mk.measurable
  have hEq:F=ᵐ[(volume:Measure (BVSpace d))]H:=hF.1.ae_eq_mk
  have hHi:Integrable H volume:=hF.congr hEq
  let K:=densityPolar volume H hHm hHi (fun φ hφ hK v=>by
    rw [hIBP φ hφ hK v]
    apply integral_congr_ae
    filter_upwards [hEq] with x hx
    rw [hx])
  exact ⟨K,withDensity_absolutelyContinuous _ _⟩

/-- Necessity direction of the aperture threshold, on a concrete actual
nonnegative compactly supported BV box. No general jump structure theorem
is required: the positive face measure and actual trace density force a
nonzero singular distributional variation. -/
theorem actual_aperture_lt_one_counterexample {n:ℕ} {α:ℝ} (hα:0<α) (h1:α<1):
    ∃ g:BVSpace (n+1)→ℝ,ActualBV g ∧ (∀ y,0≤g y) ∧
      ¬ActualW11LocalGlobalGradient (actualMaxReal α g):=by
  let i:Fin (n+1):=0
  let g:=faceBoxData i
  refine ⟨g,faceBoxData_BV i,faceBoxData_nonneg i,?_⟩
  intro hW
  obtain ⟨K,hAC⟩:=actualW11_has_ac_polar hW
  have hμ:K.mass (faceDisk i)=0:=hAC (faceDisk_volume_null i)
  have hBad:∀ x∈faceDisk i,¬Tendsto (ballMeanOscillation (actualMaxReal α g) x) (𝓝[>] 0) (𝓝 0):=by
    intro x hx
    have he:‖EuclideanSpace.single i (1:ℝ)‖=1:=by simp
    have hJump:actualMaxReal α g x<1:=by
      unfold actualMaxReal g
      rw [faceBoxData_max_exact i hα.le hx]
      have H:=capRate_lt_one hα h1 he
      have H' := (ENNReal.toReal_lt_toReal (ne_top_of_lt (H.trans ENNReal.one_lt_top)) ENNReal.one_ne_top).mpr H
      simpa only [ENNReal.toReal_one] using H'
    exact actual_step_output_oscillation_not_zero hα (a:=0) (b:=1) (by norm_num) (by norm_num)
      (faceBoxData_measurable i) (faceBoxData_BV i).1 (faceBoxData_nonneg i) hW.1 x _ he
      (faceBoxData_step_model i hx) hJump
  have H:=bad_oscillation_null_on_measure_null hW.1 K hμ hBad
  exact (faceDisk_Hausdorff_positive i).ne' H

end
end R136
