import PlanarFourier.OSTTreeGeometry
import PlanarFourier.PhaseBasic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace PlanarFourier.OST
open Real Set MeasureTheory
open scoped Classical FourierTransform SchwartzMap Topology
noncomputable section

/-- One smooth step, with transition on (-1/100,1/100).
The sin/cos factorization supplies a genuinely smooth square root,
including where the window vanishes. -/
def edgeAngle (t:ℝ):ℝ := (Real.pi/2)*Real.smoothTransition (50*t+1/2)
def edgeSin (t:ℝ):ℝ := Real.sin (edgeAngle t)
def edgeCos (t:ℝ):ℝ := Real.cos (edgeAngle t)
def edgeStep (t:ℝ):ℝ := edgeSin t ^ 2

lemma edgeAngle_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) edgeAngle:=by
  unfold edgeAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
lemma edgeSin_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) edgeSin:=Real.contDiff_sin.comp edgeAngle_smooth
lemma edgeCos_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) edgeCos:=Real.contDiff_cos.comp edgeAngle_smooth
lemma angle_zero {t:ℝ}(h:t≤-1/100):edgeAngle t=0:=by
  unfold edgeAngle;rw [Real.smoothTransition.zero_of_nonpos (by linarith)];ring
lemma angle_full {t:ℝ}(h:1/100≤t):edgeAngle t=Real.pi/2:=by
  unfold edgeAngle;rw [Real.smoothTransition.one_of_one_le (by linarith)];ring
lemma edgeSin_zero {t:ℝ}(h:t≤-1/100):edgeSin t=0:=by unfold edgeSin;rw [angle_zero h,Real.sin_zero]
lemma edgeSin_full {t:ℝ}(h:1/100≤t):edgeSin t=1:=by unfold edgeSin;rw [angle_full h,Real.sin_pi_div_two]
lemma edgeCos_zero {t:ℝ}(h:1/100≤t):edgeCos t=0:=by unfold edgeCos;rw [angle_full h,Real.cos_pi_div_two]
lemma edgeCos_full {t:ℝ}(h:t≤-1/100):edgeCos t=1:=by unfold edgeCos;rw [angle_zero h,Real.cos_zero]
lemma edgeStep_zero {t:ℝ}(h:t≤-1/100):edgeStep t=0:=by simp [edgeStep,edgeSin_zero h]
lemma edgeStep_full {t:ℝ}(h:1/100≤t):edgeStep t=1:=by simp [edgeStep,edgeSin_full h]
lemma edge_trig (t:ℝ):edgeSin t^2+edgeCos t^2=1:=Real.sin_sq_add_cos_sq _
lemma edgeSin_abs_le (t:ℝ):|edgeSin t|≤1:=abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
lemma edgeCos_abs_le (t:ℝ):|edgeCos t|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

def rawModelRoot (ρ:TreeClass)(u:ℝ):ℝ :=
  edgeSin ((2:ℝ)^(-predecessorExponent ρ)*(u+1/2))*edgeCos (u-1/2)

def modelRoot (ρ:TreeClass)(u:ℝ):ℝ :=
  rawModelRoot ρ (if classReflected ρ then -u else u)

lemma predecessorScale_bounds (ρ:TreeClass):(1:ℝ)/2≤(2:ℝ)^(-predecessorExponent ρ) ∧
    (2:ℝ)^(-predecessorExponent ρ)≤2:=by
  fin_cases ρ <;> norm_num [predecessorExponent]
lemma rawModelRoot_smooth (ρ:TreeClass):ContDiff ℝ (↑(⊤:ℕ∞)) (rawModelRoot ρ):=by
  unfold rawModelRoot
  exact (edgeSin_smooth.comp (by fun_prop)).mul (edgeCos_smooth.comp (by fun_prop))
lemma modelRoot_smooth (ρ:TreeClass):ContDiff ℝ (↑(⊤:ℕ∞)) (modelRoot ρ):=by
  unfold modelRoot
  split
  · exact (rawModelRoot_smooth ρ).comp (by fun_prop)
  · exact rawModelRoot_smooth ρ
lemma rawModelRoot_sq (ρ:TreeClass)(u:ℝ):
    rawModelRoot ρ u ^2 =
      edgeStep ((2:ℝ)^(-predecessorExponent ρ)*(u+1/2))-edgeStep (u-1/2):=by
  have hscale:=(predecessorScale_bounds ρ).1
  by_cases hu:u≤49/100
  · have h:u-1/2≤-1/100:=by linarith
    unfold rawModelRoot
    rw [edgeCos_full h,mul_one,edgeStep_zero h,sub_zero]
    rfl
  · have hleft:1/100≤(2:ℝ)^(-predecessorExponent ρ)*(u+1/2):=by
      have hu':0≤u+1/2:=by linarith
      nlinarith [mul_le_mul_of_nonneg_right hscale hu']
    unfold rawModelRoot
    rw [edgeSin_full hleft,one_mul,edgeStep_full hleft]
    unfold edgeStep
    linarith [edge_trig (u-1/2)]
lemma rawModelRoot_outside (ρ:TreeClass){u:ℝ}(hu:|u|≥13/25):rawModelRoot ρ u=0:=by
  have hscale:=(predecessorScale_bounds ρ).1
  rcases le_or_gt 0 u with hp|hn
  · rw [abs_of_nonneg hp] at hu
    unfold rawModelRoot
    rw [edgeCos_zero (by linarith),mul_zero]
  · rw [abs_of_neg hn] at hu
    have hneg:u+1/2≤0:=by linarith
    have hleft:(2:ℝ)^(-predecessorExponent ρ)*(u+1/2)≤-1/100:=by
      nlinarith [mul_le_mul_of_nonpos_right hscale hneg]
    unfold rawModelRoot
    rw [edgeSin_zero hleft,zero_mul]
lemma modelRoot_outside (ρ:TreeClass){u:ℝ}(hu:13/25≤|u|):modelRoot ρ u=0:=by
  unfold modelRoot
  split
  · apply rawModelRoot_outside; simpa using hu
  · exact rawModelRoot_outside ρ hu
lemma modelRoot_abs_le (ρ:TreeClass)(u:ℝ):|modelRoot ρ u|≤1:=by
  have H:∀v, |rawModelRoot ρ v|≤1:=by
    intro v;unfold rawModelRoot;rw [abs_mul]
    exact mul_le_one₀ (edgeSin_abs_le _) (abs_nonneg _) (edgeCos_abs_le _)
  unfold modelRoot;split <;> exact H _

def schwartzCompactReal (f:ℝ→ℂ)(hf:ContDiff ℝ (↑(⊤:ℕ∞)) f)(hcs:HasCompactSupport f):𝓢(ℝ,ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g:ℝ→ℝ:=fun x=>‖x‖^k*‖iteratedFDeriv ℝ j f x‖
    have hg:Continuous g:=(continuous_norm.pow k).mul
      ((hf.continuous_iteratedFDeriv (m:=j) (by exact_mod_cast (le_top:(j:ℕ∞)≤⊤))).norm)
    have hcs':HasCompactSupport (iteratedFDeriv ℝ j f):=hcs.iteratedFDeriv j
    obtain ⟨C,hC⟩:=hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x=>?_⟩
    by_cases hx:x∈tsupport (iteratedFDeriv ℝ j f)
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero:iteratedFDeriv ℝ j f x=0:=
        Function.notMem_support.mp (fun hh=>hx (subset_tsupport _ hh))
      simp [hzero]

def modelRootSchwartz (ρ:TreeClass):𝓢(ℝ,ℂ):=
  schwartzCompactReal (fun u=>↑(modelRoot ρ u)) (Complex.ofRealCLM.contDiff.comp (modelRoot_smooth ρ))
    (by
      apply HasCompactSupport.intro (isCompact_Icc (a:=(-13/25:ℝ)) (b:=13/25))
      intro u hu
      have h:13/25≤|u|:=by
        by_contra hh
        have hab:=abs_lt.mp (lt_of_not_ge hh)
        exact hu ⟨by linarith [hab.1],hab.2.le⟩
      rw [modelRoot_outside ρ h,Complex.ofReal_zero])

def modelKernel (ρ:TreeClass):𝓢(ℝ,ℂ):=(SchwartzMap.fourierTransformCLE ℂ).symm (modelRootSchwartz ρ)

end
end PlanarFourier.OST
