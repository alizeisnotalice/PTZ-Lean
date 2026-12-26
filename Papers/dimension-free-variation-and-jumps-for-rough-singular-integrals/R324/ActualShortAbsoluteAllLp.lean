import R324.ActualShortOffsetExhaustionLp
import R324.ActualProbabilityShiftLp
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
def shortAbsoluteNormC (m:ℕ)(p:ℝ):ℝ≥0∞:=
  (shortDecayC p)^(1/p)*shortRootBudget m (shortDecayExponent p/p)
lemma shortAbsoluteNormC_finite (m:ℕ){p:ℝ}(hp:1<p):shortAbsoluteNormC m p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (shortDecayC_finite hp))
    (shortRootBudget_finite m (div_pos (shortDecayExponent_pos hp) (by linarith)))

theorem actual_short_absolute_class_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hA:circularEnergyL1 K≤1)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m)(S:Finset ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f){p:ℝ}(hp:1<p):
    (∫⁻x, (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2))≤
      (shortAbsoluteNormC m p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨M,hB⟩:=hf.bounded
  have hM:0≤M:=(norm_nonneg (f 0)).trans (hB 0)
  have hD:BoundedData volume f:=⟨hf.continuous.measurable,hf.integrable,M,hM,hB⟩
  let F:=fun n x=>(shortVectorRoot K S (fun j=>shortOffsetSumInput (centeredOffsets n) j f) x)^p
  have hm:∀n,Measurable (F n):=fun n=>(shortVectorRoot_measurable hmK _ (fun j=>(hf.shortSum _ _).continuous.measurable)).pow_const _
  have hPoint:∀x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2)≤liminf (fun n=>F n x) atTop:=by
    intro x
    unfold F shortVectorRoot
    have hL:Tendsto (fun n=>∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (shortOffsetSumInput (centeredOffsets n) j f) x)^2) atTop
        (𝓝 (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)):=by
      apply tendsto_finset_sum
      intro j hj
      have hh:=(ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (actual_short_abs_offset_limit hmK hK hZero j ((2:ℝ)^j) hf x)
      simpa [ENNReal.rpow_natCast] using hh
    have hL2:=(ENNReal.continuous_rpow_const (y:=p/2)).continuousAt.tendsto.comp hL
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    exact hL2.liminf_eq.ge
  refine (lintegral_mono hPoint).trans ((lintegral_liminf_le hm).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤(shortAbsoluteNormC m p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro n
    have hh:=actual_short_summed_offsets_Lp hmK hK hZero m hA hAtom S (centeredOffsets n) hD hp
    have hP:=ENNReal.rpow_le_rpow hh (by linarith:0≤p)
    rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hP
    unfold shortAbsoluteNormC
    simpa [F,mul_assoc] using hP
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)

theorem actual_short_absolute_bounded_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hA:circularEnergyL1 K≤1)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m)
    (S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    (∫⁻x, (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2))≤
      (shortAbsoluteNormC m p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let g:=inputMollified f
  have hmg:∀n,Measurable (g n):=fun n=>(inputMollifiedSchwartz hmf hM n).continuous.measurable
  have hBg:∀n x,‖g n x‖≤M:=fun n=>inputMollified_bound hmf hM n
  have hLim:=actual_inputMollified_ae_tendsto hmf hM
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>shortAbsAmplitude K ((2:ℝ)^j) (g n) x) atTop
      (𝓝 (shortAbsAmplitude K ((2:ℝ)^j) f x)):=
    fun j=>actual_shortAbsAmplitude_ae_limit hmK hK _ g f hmg hmf hBg hM hLim
  let F:=fun n x=>(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (g n) x)^2)^(p/2)
  have hmF:∀n,Measurable (F n):=fun n=>(Finset.measurable_sum _ (fun j _=>(shortAbsAmplitude_measurable hmK _ (hmg n)).pow_const (2:ℕ))).pow_const _
  have hP:∀ᵐx:Plane ∂volume,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2)≤liminf (fun n=>F n x) atTop:=by
    filter_upwards [ae_all_iff.mpr hEach] with x hx
    have ht:Tendsto (fun n=>∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (g n) x)^2) atTop
       (𝓝 (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)):=by
      apply tendsto_finset_sum
      intro j hj
      have hh:=(ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (hx j)
      simpa [ENNReal.rpow_natCast] using hh
    exact ((ENNReal.continuous_rpow_const (y:=p/2)).continuousAt.tendsto.comp ht).liminf_eq.ge
  refine (lintegral_mono_ae hP).trans ((lintegral_liminf_le hmF).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤(shortAbsoluteNormC m p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro n
    exact (actual_short_absolute_class_Lp hmK hK hZero m hA hAtom S (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hp).trans
      (mul_le_mul_left' (actual_inputMollified_Lp_contraction hmf n hp.le) _)
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)
end
end R324
