import R411.MainFiveIngredients
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2600000

def facetCutoff (t : ℝ) : ℂ := Complex.ofReal (1-Real.smoothTransition ((t^2-1)/3))

lemma facetCutoff_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) facetCutoff := by
  unfold facetCutoff
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma facetCutoff_zero (t : ℝ) (ht : 2≤|t|) : facetCutoff t=0 := by
  unfold facetCutoff
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs t, sq_nonneg (|t|-2)] : 1≤(t^2-1)/3)]
  norm_num

lemma facetCutoff_one (t : ℝ) (ht : |t|≤1) : facetCutoff t=1 := by
  unfold facetCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t,abs_nonneg t,mul_nonneg (sub_nonneg.mpr ht) (show 0≤1+|t| by positivity)] : (t^2-1)/3≤0)]
  norm_num

def facetRadialCutoff : ActualSmoothCompactLowCutoff where
  χ := facetCutoff
  measurable := facetCutoff_contDiff.continuous.measurable
  bound t := by
    unfold facetCutoff
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg ((t^2-1)/3)]
  one t ht ht0 := facetCutoff_one t (by rwa [abs_of_nonneg ht0])
  smooth := facetCutoff_contDiff
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) 2)
    intro t ht
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    by_contra! H
    exact (Function.mem_support.mp ht) (facetCutoff_zero t H.le)
  even t := by unfold facetCutoff; rw [neg_sq]

def facetAmbientCutoff (n : ℕ) (x : DVec n) : ℂ := facetCutoff ‖x‖

lemma facetAmbientCutoff_contDiff (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (facetAmbientCutoff n) := by
  have H : facetAmbientCutoff n = fun x : DVec n=>Complex.ofReal (1-Real.smoothTransition ((inner ℝ x x-1)/3)) := by
    funext x
    unfold facetAmbientCutoff facetCutoff
    rw [real_inner_self_eq_norm_sq]
  rw [H]
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const |>.div_const 3))

lemma facetAmbientCutoff_compact (n : ℕ) : HasCompactSupport (facetAmbientCutoff n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:DVec n) 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! H
  exact (Function.mem_support.mp hx) (facetCutoff_zero ‖x‖ (by rw [abs_of_nonneg (norm_nonneg x)]; exact H.le))

def facetAmbientSchwartz (n : ℕ) : 𝓢(DVec n,ℂ) where
  toFun := facetAmbientCutoff n
  smooth' := facetAmbientCutoff_contDiff n
  decay' k j := by
    let g : DVec n→ℝ := fun x=>‖x‖^k*‖iteratedFDeriv ℝ j (facetAmbientCutoff n) x‖
    have hg : Continuous g := (continuous_norm.pow k).mul (((facetAmbientCutoff_contDiff n).continuous_iteratedFDeriv (m:=j) (by exact_mod_cast (le_top:(j:ℕ∞)≤⊤))).norm)
    have hcs' : HasCompactSupport (iteratedFDeriv ℝ j (facetAmbientCutoff n)) := (facetAmbientCutoff_compact n).iteratedFDeriv j
    obtain ⟨C,hC⟩ := hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x=>?_⟩
    by_cases hx : x∈tsupport (iteratedFDeriv ℝ j (facetAmbientCutoff n))
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j (facetAmbientCutoff n) x=0 := Function.notMem_support.mp (fun hh=>hx (subset_tsupport _ hh))
      simp [hzero]

def facetAmbientInverse (n : ℕ) : 𝓢(DVec n,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E:=DVec n)) (SchwartzMap.fourierTransformCLM ℂ (facetAmbientSchwartz n))

lemma facetAmbientInverse_fourier (n : ℕ) (ξ : DVec n) :
    𝓕 (facetAmbientInverse n : DVec n→ℂ) ξ=facetAmbientCutoff n ξ := by
  have H : (facetAmbientInverse n : DVec n→ℂ)=𝓕⁻ (facetAmbientSchwartz n : DVec n→ℂ) := by
    funext x
    exact (Real.fourierIntegralInv_eq_fourierIntegral_neg (facetAmbientSchwartz n : DVec n→ℂ) x).symm
  rw [H,Continuous.fourier_inversion_inv (facetAmbientSchwartz n).continuous (facetAmbientSchwartz n).integrable (SchwartzMap.fourierTransformCLM ℂ (facetAmbientSchwartz n)).integrable]
  rfl

end
end R411
