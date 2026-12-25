import R17.ScaledBumpCancellation
import R17.AverageDerivative
import R17.ActualGradientGrid

namespace R17
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual convolution sample H_s from one fixed normalized unit bump.
We may choose the compactly supported Lipschitz tent as kernel; the
smooth input ensures H_s is differentiable. -/
def bumpAverage (s:ℝ) (g:X d→ℝ) (x:X d):ℝ:=
    ∫ z,g (x-s • z) ∂bumpLaw d 1

def bumpAverageDerivative (s:ℝ) (g:X d→ℝ) (x:X d):X d→L[ℝ]ℝ:=
    ∫z,fderiv ℝ g (x-s • z) ∂bumpLaw d 1

lemma bumpAverage_hasFDerivAt (s:ℝ) {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) (x:X d):
    HasFDerivAt (bumpAverage s g) (bumpAverageDerivative s g x) x:=by
  let μ:=bumpLaw d 1
  letI:IsProbabilityMeasure μ:=bumpLaw_probability (by norm_num)
  let F:X d→X d→ℝ:=fun x z=>g (x-s • z)
  let F':X d→X d→(X d→L[ℝ]ℝ):=fun x z=>fderiv ℝ g (x-s • z)
  obtain ⟨B,hB,hbound⟩:=contDiff_derivative_bounded hg hgc
  obtain ⟨A,hA⟩:=hgc.exists_bound_of_continuous hg.continuous
  have hder:∀x z,HasFDerivAt (fun y=>F y z) (F' x z) x:=by
    intro x z
    have H:=(hg.differentiable (by norm_num) (x-s • z)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (s • z))
    simpa [F,F',ContinuousLinearMap.comp_id] using H
  change HasFDerivAt (fun x=>∫z,F x z ∂μ) (∫z,F' x z ∂μ) x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (F':=F') (ε:=1) (bound:=fun _=>B) one_pos
  · exact Eventually.of_forall fun x=>(show Continuous (F x) by dsimp [F];exact hg.continuous.comp (by fun_prop)).aestronglyMeasurable
  · apply (integrable_const A : Integrable (fun _:X d=>A) μ).mono'
    · exact (show Continuous (F x) by dsimp [F];exact hg.continuous.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun z=>hA (x-s • z))
  · exact (show Continuous (F' x) by
      dsimp [F'];exact (hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall (fun z x _=>hbound (x-s • z))
  · exact integrable_const B
  · exact Eventually.of_forall (fun z x _=>hder x z)

lemma bumpAverageDerivative_apply (s:ℝ) {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) (x v:X d):
    bumpAverageDerivative s g x v=∫z,fderiv ℝ g (x-s • z) v ∂bumpLaw d 1:=by
  let μ:=bumpLaw d 1
  letI:IsProbabilityMeasure μ:=bumpLaw_probability (by norm_num)
  obtain ⟨B,hB,hBd⟩:=contDiff_derivative_bounded hg hgc
  have H:Integrable (fun z=>fderiv ℝ g (x-s • z)) μ:=by
    apply (integrable_const B : Integrable (fun _:X d=>B) μ).mono'
    · exact ((hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun z=>hBd (x-s • z))
  unfold bumpAverageDerivative
  rw [ContinuousLinearMap.integral_apply H]

/-- Exact reflected affine Haar substitution for the actual bump
average. The normalized physical density really is dilatedKernel. -/
theorem bumpAverage_density {s:ℝ} (hs:0<s) (g:X d→ℝ) (x:X d):
    bumpAverage s g x=∫y,dilatedKernel (normalizedBump 1) s x y*g y ∂volume:=by
  unfold bumpAverage
  rw [bumpLaw_integral (by norm_num : (0:ℝ)<1)]
  let F:=fun z:X d=>normalizedBump 1 (-z)*g (x+s • z)
  have H:=scaled_translate_integral F hs x
  have he:∀y:X d,(s^d)⁻¹*F (s⁻¹ • (y-x))=dilatedKernel (normalizedBump 1) s x y*g y:=by
    intro y
    unfold F dilatedKernel
    rw [←smul_neg,neg_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,show x+(y-x)=y by abel]
    ring
  simp_rw [he] at H
  rw [H,←integral_neg_eq_self (f:=F)]
  unfold F
  simp [sub_eq_add_neg,smul_neg]

/-- Literal derivative of H_s against the true directional gradient
density of the input, with no numerical or abstract derivative model. -/
theorem bumpAverage_gradient_density {s:ℝ} (hs:0<s) {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) (x v:X d):
    fderiv ℝ (bumpAverage s g) x v=
      ∫y,dilatedKernel (normalizedBump 1) s x y*fderiv ℝ g y v ∂volume:=by
  rw [(bumpAverage_hasFDerivAt s hg hgc x).fderiv,bumpAverageDerivative_apply s hg hgc]
  exact bumpAverage_density hs (fun y=>fderiv ℝ g y v) x

end
end R17
