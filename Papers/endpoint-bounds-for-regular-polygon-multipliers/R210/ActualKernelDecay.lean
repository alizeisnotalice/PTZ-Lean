import R210.ActualFourierDerivative
import R210.ActualKernelWeight
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Uniform sixth-order kernel decay for a genuine Fourier multiplier.
The input bounds are ordinary L¹ bounds of derivatives of the real symbol. -/
theorem actual_kernel_decay (s:𝓢(Plane,ℂ)) {B:ℝ} (hB:0≤B)
    (h0:(∫ ξ,‖s ξ‖)≤B) (h6:∀ i:Fin 2,(∫ ξ,‖partialIter i 6 s ξ‖)≤B) :
    ∀ x,‖(spectrumOfSchwartz s).inverse x‖≤729*B*weight x:=by
  intro x
  let a:=max 1 (max |x 0| |x 1|)
  have ha:0<a:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha1:1≤a:=le_max_left _ _
  have ha0:|x 0|≤a:=(le_max_left _ _).trans (le_max_right _ _)
  have ha2:|x 1|≤a:=(le_max_right _ _).trans (le_max_right _ _)
  have hScale:weightScale x≤3*a:=by unfold weightScale;linarith
  have hPoint: a^6*‖(spectrumOfSchwartz s).inverse x‖≤B:=by
    unfold a
    rcases le_total (max |x 0| |x 1|) 1 with H|H
    · rw [max_eq_left H,one_pow,one_mul];exact ((spectrumOfSchwartz s).inverse_bound x).trans h0
    · rw [max_eq_right H]
      have hPi:1≤2*Real.pi:=by linarith [Real.pi_gt_three]
      have hI (i:Fin 2):|x i|^6*‖(spectrumOfSchwartz s).inverse x‖≤B:=by
        have H1:|x i|≤2*Real.pi*|x i|:=le_mul_of_one_le_left (abs_nonneg _) hPi
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) H1 6) (norm_nonneg _)).trans
          ((actual_partial_moment s i 6 x).trans (h6 i))
      rcases le_total |x 0| |x 1| with hh|hh
      · rw [max_eq_right hh];exact hI 1
      · rw [max_eq_left hh];exact hI 0
  have hWeight:0<weightScale x:=by linarith [scale_ge_one x]
  have H1:(weightScale x)^6*‖(spectrumOfSchwartz s).inverse x‖≤729*B:=by
    have HH:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hWeight.le hScale 6) (norm_nonneg ((spectrumOfSchwartz s).inverse x))
    calc
      _≤(3*a)^6*‖(spectrumOfSchwartz s).inverse x‖:=HH
      _=729*(a^6*‖(spectrumOfSchwartz s).inverse x‖):=by ring
      _≤729*B:=mul_le_mul_of_nonneg_left hPoint (by norm_num)
  unfold weight
  rw [show (-6:ℤ)= -(6:ℤ) by decide,zpow_neg]
  change ‖(spectrumOfSchwartz s).inverse x‖≤729*B*(weightScale x^6)⁻¹
  rw [←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hWeight _)).mpr (by simpa [mul_comm] using H1)

end
end R210.Actual
