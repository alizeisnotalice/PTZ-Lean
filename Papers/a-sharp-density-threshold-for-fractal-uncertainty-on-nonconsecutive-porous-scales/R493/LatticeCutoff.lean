import R493.FrequencyLocalization
import R493.LatticeGeometry
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical SchwartzMap FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2200000

lemma translation_temperate {d : ℕ} (a : DVec d) :
    (fun x : DVec d=>x-a).HasTemperateGrowth := by
  apply Function.HasTemperateGrowth.of_fderiv
    (k:=1) (C:=1+‖a‖)
  · have heq : fderiv ℝ (fun x : DVec d=>x-a)=fun _ => ContinuousLinearMap.id ℝ (DVec d) := by
      funext x
      exact ((hasFDerivAt_id x).sub_const a).fderiv
    rw [heq]
    exact Function.HasTemperateGrowth.const _
  · exact differentiable_id.sub_const _
  · intro x
    have h := norm_sub_le x a
    simp only [pow_one]
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg x)]

def translateSchwartz {d : ℕ} (a : DVec d) (φ : 𝓢(DVec d,ℂ)) : 𝓢(DVec d,ℂ) :=
  SchwartzMap.compCLM ℂ (translation_temperate a)
    (⟨1,1+‖a‖,fun x=>by
      have hh := norm_add_le (x-a) a
      rw [sub_add_cancel] at hh
      simp only [pow_one]
      nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (x-a))]⟩) φ

lemma translateSchwartz_apply {d : ℕ} (a x : DVec d) (φ : 𝓢(DVec d,ℂ)) :
    translateSchwartz a φ x=φ (x-a) := rfl

lemma translateSchwartz_fourier {d : ℕ} (a ξ : DVec d) (φ : 𝓢(DVec d,ℂ)) :
    𝓕 (⇑(translateSchwartz a φ)) ξ=
      Complex.exp ((-2*Real.pi*inner ℝ a ξ:ℝ)*Complex.I)*𝓕 (⇑φ) ξ := by
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  let F (x : DVec d) := Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)*φ x
  have heq : (fun x : DVec d=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I) •
      translateSchwartz a φ x)=
      fun x=>Complex.exp ((-2*Real.pi*inner ℝ a ξ:ℝ)*Complex.I)*F (x-a) := by
    funext x
    simp only [translateSchwartz_apply, F,smul_eq_mul,←mul_assoc,←Complex.exp_add,inner_sub_left]
    congr 2
    push_cast
    ring
  rw [heq,integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self F a

/-- Rescale a true compact-frequency inverse bump so it is bounded
below on the actual normalization ball. -/
theorem cutoff_exists (d : ℕ) :
    ∃ φ : 𝓢(DVec d,ℂ), (∀ ξ,1 < ‖ξ‖→𝓕 (⇑φ) ξ=0) ∧
      ∀ x : DVec d, ‖x‖ ≤ Real.sqrt d/2 → 1≤‖φ x‖ := by
  obtain ⟨f,hf,hfreq⟩ := compactFrequency_witness d 1 (by norm_num)
  let A := ‖f 0‖/2
  have hA : 0 < A := by dsimp [A]; exact div_pos (norm_pos_iff.mpr hf) (by norm_num)
  have hU : IsOpen {x : DVec d|A < ‖f x‖} :=
    isOpen_lt continuous_const f.continuous.norm
  have h0 : (0:DVec d)∈{x : DVec d|A < ‖f x‖} := by
    change A < ‖f 0‖; dsimp [A]; linarith [norm_pos_iff.mpr hf]
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hU 0 h0
  let t := min 1 (δ/(1+Real.sqrt (d:ℝ)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htδ : t ≤ δ/(1+Real.sqrt (d:ℝ)) := min_le_right _ _
  let D := dilationChange (d:=d) t ht.ne'
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D f
  let φ : 𝓢(DVec d,ℂ) := ((A⁻¹:ℝ):ℂ)•g
  refine ⟨φ,?_,?_⟩
  · intro ξ hξ
    have hg : 𝓕 (⇑g) ξ=(actualJacobianFactor D:ℂ)*𝓕 (⇑f) (actualDualChange D ξ) :=
      fourier_comp_actualLinearChange D f ξ
    have hξ' : actualDualChange D ξ ∉ Metric.closedBall (0:DVec d) 1 := by
      intro hmem
      change actualDualChange (dilationChange t ht.ne') ξ∈Metric.closedBall 0 1 at hmem
      rw [dilationDual_apply,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.le)] at hmem
      have hh := mul_le_mul_of_nonneg_left hmem ht.le
      rw [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,mul_one] at hh
      linarith
    have heq : (φ : DVec d→ℂ)=((A⁻¹:ℝ):ℂ)•(g : DVec d→ℂ) := rfl
    have hsc : 𝓕 (⇑φ) ξ=((A⁻¹:ℝ):ℂ)*𝓕 (⇑g) ξ := by
      rw [heq,Real.fourierIntegral_eq',Real.fourierIntegral_eq',←integral_const_mul]
      congr 1
      funext x
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [hsc,hg,hfreq _ hξ',mul_zero,mul_zero]
  · intro x hx
    have hDist : t*Real.sqrt (d:ℝ)/2 < δ := by
      have HH := (le_div_iff₀ (by positivity : 0 < 1+Real.sqrt (d:ℝ))).1 htδ
      nlinarith
    have hmem : D x ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball,dist_zero_right,dilationChange_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact (by nlinarith [mul_le_mul_of_nonneg_left hx ht.le] : t*‖x‖ < δ)
    have hsmall : A < ‖f (D x)‖ := hsub hmem
    change 1≤‖((A⁻¹:ℝ):ℂ)*f (D x)‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hA.le),←div_eq_inv_mul]
    exact (le_div_iff₀ hA).2 (by linarith)

end
end R493
