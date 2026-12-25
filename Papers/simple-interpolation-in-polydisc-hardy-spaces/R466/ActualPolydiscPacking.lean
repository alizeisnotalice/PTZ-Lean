import R466.ActualProductPacking
namespace R466
open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
universe u

instance areaMeasure_sigmaFinite : SigmaFinite areaMeasure := by
  unfold areaMeasure
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0:ℝ)≤1/Real.pi)]
  rw [←ENNReal.smul_def]
  infer_instance

theorem majorize_finite_ennreal (A:ℝ≥0∞) (hA:A≠∞):A≤ENNReal.ofReal (A.toReal+1) := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),ENNReal.ofReal_toReal hA]
  exact le_self_add

theorem ratio_toReal_lt_one (x:ℝ≥0∞) (hx:x<1):x.toReal<1 := by
  have ht:x≠∞:=ne_of_lt (hx.trans ENNReal.one_lt_top)
  simpa using (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr hx

/-- Uniform genuine finite Hardy kernel packing from its signed Lq lower bound.
   All constants chosen before the finite family. -/
theorem hardy_uniform_kernel_packing (d:ℕ) (hd:0<d) {q c:ℝ} (hq:1<q) (hq2:q<2) (hc:0<c):
    ∃ N:ℕ,∃ P:ℝ,0<P ∧
      ∀ (ι:Type u) [Fintype ι] [Nonempty ι] (z:ι→Fin d→ℂ)
        (hz:∀ i j,‖z i j‖<1) (θ:ι→Fin d→Torus1)
        (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j)),
      c*(∑ i,∏ j,oneWeight (z i j))≤signAverage
        (fun ε=>∫ x,‖signedSynthesis (fun i=>hardyNormalizedKernel (z i) x) ε‖^q ∂Measure.pi (fun _:Fin d=>(volume:Measure Torus1))) →
      ENNReal.ofReal (∑ i,∏ j,oneWeight (z i j)) ≤ ENNReal.ofReal P*
        (Measure.pi (fun _:Fin d=>(volume:Measure Torus1))) (⋃ i,univ.pi (fun j=>closedBall (θ i j) ((2:ℝ)^N*(1-‖z i j‖)))):=by
  let C:ℝ:=(hardyC q).toReal+1
  let B:ℝ:=((ENNReal.ofReal 4)^q).toReal+1
  let ρE:ℝ≥0∞:=2*(2:ℝ≥0∞)^(-q)
  let ρ:ℝ:=ρE.toReal
  have hC:0<C:=by unfold C; positivity
  have hB:0<B:=by unfold B; positivity
  have hCE:hardyC q≤ENNReal.ofReal C:=majorize_finite_ennreal _ (hardyC_finite q hq)
  have hBE:(ENNReal.ofReal 4)^q≤ENNReal.ofReal B:=majorize_finite_ennreal _ (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
  have hρ:0≤ρ:=ENNReal.toReal_nonneg
  have hρ1:ρ<1:=ratio_toReal_lt_one _ (hardy_tail_ratio q hq)
  have hρE:ENNReal.ofReal ρ=ρE:=ENNReal.ofReal_toReal (ne_of_lt ((hardy_tail_ratio q hq).trans ENNReal.one_lt_top))
  obtain ⟨N,hN⟩:=choose_product_tail_index hq hq2 hc hC hρ hρ1 d
  let P:=B^d/((c*(C^d)^(-q/2))^(1/(1-q/2))-(d:ℝ)*C^d*ρ^N)
  have hP:0<P:=div_pos (pow_pos hB _) (sub_pos.mpr hN)
  refine ⟨N,P,hP,?_⟩
  intro ι inst1 inst2 z hz θ hθ hSign
  apply actual_product_sign_packing volume d hd (fun i=>hardyNormalizedKernel (z i))
    (fun i=>hardyNormalizedKernel_measurable (z i))
    (fun i j=>hardyKernelAmplitude q (z i j))
    (fun i j=>hardyKernelAmplitude_measurable q (z i j))
    (fun i j=>oneWeight (z i j)) (fun i j=>oneWeight_pos _ (hz i j))
    (fun i j=>closedBall (θ i j) ((2:ℝ)^N*(1-‖z i j‖))) (fun i j=>measurableSet_closedBall)
    hq hq2 hc hC hB hρ N (fun i x=>hardyKernel_product q (by linarith) (z i) x)
  · intro i j x
    exact (hardyAmplitude_cap q (by linarith) _ (hz i j) x).trans hBE
  · intro i j
    exact (hardy_one_mass q hq _ (hz i j)).trans (mul_le_mul_right' hCE _)
  · intro i j
    have H:=hardy_one_tail q hq _ (hz i j) _ (hθ i j) N
    change _≤ENNReal.ofReal (C*ρ^N)*_
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_pow hρ,hρE]
    exact H.trans (mul_le_mul_right' (mul_le_mul_right' hCE _) _)
  · exact hSign
  · exact hN

/-- Uniform true normalized product Bergman kernel packing, using actual ambient
   area and zero extension from the open polydisc. -/
theorem bergman_uniform_kernel_packing (d:ℕ) (hd:0<d) {q c:ℝ} (hq:1<q) (hq2:q<2) (hc:0<c):
    ∃ N:ℕ,∃ P:ℝ,0<P ∧
      ∀ (ι:Type u) [Fintype ι] [Nonempty ι] (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<1),
      c*(∑ i,∏ j,(oneWeight (z i j))^2)≤signAverage
        (fun ε=>∫ x,‖signedSynthesis (fun i=>bergmanNormalizedKernel (z i) x) ε‖^q ∂Measure.pi (fun _:Fin d=>areaMeasure)) →
      ENNReal.ofReal (∑ i,∏ j,(oneWeight (z i j))^2) ≤ ENNReal.ofReal P*
        (Measure.pi (fun _:Fin d=>areaMeasure)) (⋃ i,univ.pi (fun j=>closedBall (z i j) ((2:ℝ)^N*(1-‖z i j‖)))):=by
  let C:ℝ:=(bergmanC q).toReal+1
  let B:ℝ:=((ENNReal.ofReal 4)^(2*q)).toReal+1
  let ρE:ℝ≥0∞:=4*(2:ℝ≥0∞)^(-(2*q))
  let ρ:ℝ:=ρE.toReal
  have hC:0<C:=by unfold C; positivity
  have hB:0<B:=by unfold B; positivity
  have hCE:bergmanC q≤ENNReal.ofReal C:=majorize_finite_ennreal _ (bergmanC_finite q hq)
  have hBE:(ENNReal.ofReal 4)^(2*q)≤ENNReal.ofReal B:=majorize_finite_ennreal _ (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
  have hρ:0≤ρ:=ENNReal.toReal_nonneg
  have hρ1:ρ<1:=ratio_toReal_lt_one _ (bergman_tail_ratio q hq)
  have hρE:ENNReal.ofReal ρ=ρE:=ENNReal.ofReal_toReal (ne_of_lt ((bergman_tail_ratio q hq).trans ENNReal.one_lt_top))
  obtain ⟨N,hN⟩:=choose_product_tail_index hq hq2 hc hC hρ hρ1 d
  let P:=B^d/((c*(C^d)^(-q/2))^(1/(1-q/2))-(d:ℝ)*C^d*ρ^N)
  have hP:0<P:=div_pos (pow_pos hB _) (sub_pos.mpr hN)
  refine ⟨N,P,hP,?_⟩
  intro ι inst1 inst2 z hz hSign
  apply actual_product_sign_packing areaMeasure d hd (fun i=>bergmanNormalizedKernel (z i))
    (fun i=>bergmanNormalizedKernel_measurable (z i))
    (fun i j=>bergmanKernelAmplitude q (z i j))
    (fun i j=>bergmanKernelAmplitude_measurable q (z i j))
    (fun i j=>(oneWeight (z i j))^2) (fun i j=>pow_pos (oneWeight_pos _ (hz i j)) _)
    (fun i j=>closedBall (z i j) ((2:ℝ)^N*(1-‖z i j‖))) (fun i j=>measurableSet_closedBall)
    hq hq2 hc hC hB hρ N (fun i x=>bergmanKernel_product q (by linarith) (z i) x)
  · intro i j x
    exact (bergmanAmplitude_cap q (by linarith) _ (hz i j) x).trans hBE
  · intro i j
    exact (bergman_one_mass q hq _ (hz i j)).trans (mul_le_mul_right' hCE _)
  · intro i j
    have H:=bergman_one_tail q hq _ (hz i j) N
    change _≤ENNReal.ofReal (C*ρ^N)*_
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_pow hρ,hρE]
    exact H.trans (mul_le_mul_right' (mul_le_mul_right' hCE _) _)
  · exact hSign
  · exact hN
end
end R466
