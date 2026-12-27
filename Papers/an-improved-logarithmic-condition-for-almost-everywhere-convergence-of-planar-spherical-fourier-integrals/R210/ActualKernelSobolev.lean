import R210.ActualKernelDecay
import R210.ActualSumSpectrum
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

lemma scale_four_bound (x:Plane):weightScale x^4≤81*(1+|x 0|^4+|x 1|^4):=by
  let a:=max 1 (max |x 0| |x 1|)
  have ha:0≤a:=le_trans zero_le_one (le_max_left _ _)
  have ha1:1≤a:=le_max_left _ _
  have ha0:|x 0|≤a:=(le_max_left _ _).trans (le_max_right _ _)
  have ha2:|x 1|≤a:=(le_max_right _ _).trans (le_max_right _ _)
  have H:weightScale x≤3*a:=by unfold weightScale;linarith
  have hA:a^4≤1+|x 0|^4+|x 1|^4:=by
    unfold a
    rcases le_total (max |x 0| |x 1|) 1 with h|h
    · rw [max_eq_left h];nlinarith [pow_nonneg (abs_nonneg (x 0)) 4,pow_nonneg (abs_nonneg (x 1)) 4]
    · rw [max_eq_right h];rcases le_total |x 0| |x 1| with hh|hh
      · rw [max_eq_right hh];nlinarith [pow_nonneg (abs_nonneg (x 0)) 4]
      · rw [max_eq_left hh];nlinarith [pow_nonneg (abs_nonneg (x 1)) 4]
  calc
    _≤(3*a)^4:=pow_le_pow_left₀ (by linarith [scale_ge_one x]) H 4
    _=81*a^4:=by ring
    _≤_:=mul_le_mul_of_nonneg_left hA (by norm_num)

lemma partial_second_moment_point (s:𝓢(Plane,ℂ)) (i:Fin 2) (x:Plane):
    |x i|^4*‖(spectrumOfSchwartz s).inverse x‖^2≤
      ‖(spectrumOfSchwartz (partialIter i 2 s)).inverse x‖^2:=by
  rw [actual_inverse_partial_iter,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity:0≤(2:ℝ)),abs_of_nonneg Real.pi_pos.le,mul_pow,←pow_mul]
  norm_num only [Nat.reduceMul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])) 4

/-- True Fourier Sobolev estimate using just two pure second derivatives.
This is the actual cancellation bound for a linear combination of
anisotropically normalized packets, with no assumption on Fourier norms. -/
theorem actual_kernel_sobolev (s:𝓢(Plane,ℂ)):
    (∫ x,‖(spectrumOfSchwartz s).inverse x‖)≤
      Real.sqrt (∫ x,weightMoment x)*Real.sqrt (81*((∫ ξ,‖s ξ‖^2)+
        (∫ ξ,‖partialIter 0 2 s ξ‖^2)+(∫ ξ,‖partialIter 1 2 s ξ‖^2))) :=by
  let K:Plane→ℂ:=(spectrumOfSchwartz s).inverse
  let U:Plane→ℝ:=fun x=>(weightScale x)^2*‖K x‖
  let V:Plane→ℝ:=fun x=>(weightScale x)^(-2:ℤ)
  let Q0:Plane→ℂ:=(spectrumOfSchwartz (partialIter 0 2 s)).inverse
  let Q1:Plane→ℂ:=(spectrumOfSchwartz (partialIter 1 2 s)).inverse
  have hS:∀ x,0<weightScale x:=fun x=>by linarith [scale_ge_one x]
  have hV:∀ x,V x^2=weightMoment x:=by
    intro x
    rw [weightMoment_eq]
    unfold V
    rw [←zpow_natCast ((weightScale x)^(-2:ℤ)) 2,←zpow_mul]
    norm_num
  have hVm:Measurable V:=by
    unfold V;apply Continuous.measurable
    apply Continuous.zpow₀ (by unfold weightScale;fun_prop)
    intro x;exact Or.inl (hS x).ne'
  have hV2:MemLp V 2 volume:=by
    apply (memLp_two_iff_integrable_sq_norm hVm.aestronglyMeasurable).mpr
    simp only [Real.norm_eq_abs,sq_abs,hV]
    exact weightMoment_integrable
  have hU0:∀ x,0≤U x:=fun x=>mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hV0:∀ x,0≤V x:=fun x=>(zpow_pos (hS x) _).le
  have hUm:Measurable U:=by
    unfold U K
    exact ((show Continuous weightScale from by unfold weightScale;fun_prop).pow 2).measurable.mul
      (spectrumOfSchwartz s).inverse_continuous.norm.measurable
  have hB:∀ x,U x^2≤81*(‖K x‖^2+‖Q0 x‖^2+‖Q1 x‖^2):=by
    intro x
    unfold U
    rw [mul_pow,←pow_mul];norm_num only [Nat.reduceMul]
    refine (mul_le_mul_of_nonneg_right (scale_four_bound x) (sq_nonneg _)).trans ?_
    have h0:=partial_second_moment_point s 0 x
    have h1:=partial_second_moment_point s 1 x
    change |x 0|^4*‖K x‖^2≤‖Q0 x‖^2 at h0
    change |x 1|^4*‖K x‖^2≤‖Q1 x‖^2 at h1
    nlinarith
  have hInt (t:𝓢(Plane,ℂ)):Integrable (fun x=>‖(spectrumOfSchwartz t).inverse x‖^2):=
    (memLp_two_iff_integrable_sq_norm (spectrumOfSchwartz t).inverse_mem2.aestronglyMeasurable).mp (spectrumOfSchwartz t).inverse_mem2
  have hi:Integrable (fun x=>81*(‖K x‖^2+‖Q0 x‖^2+‖Q1 x‖^2)):=
    (((hInt s).add (hInt (partialIter 0 2 s))).add (hInt (partialIter 1 2 s))).const_mul _
  have hUi:Integrable (fun x=>U x^2):=hi.mono' (hUm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hB x)
  have hU2:MemLp U 2 volume:=by
    apply (memLp_two_iff_integrable_sq_norm hUm.aestronglyMeasurable).mpr
    simpa [Real.norm_eq_abs,sq_abs] using hUi
  have HH:=weighted_cs_real hV2 hU2 hV0 hU0
  have hVU:∀ x,V x*U x=‖K x‖:=by
    intro x;unfold V U
    rw [←mul_assoc,←zpow_natCast (weightScale x) 2,←zpow_add₀ (hS x).ne'];norm_num
  simp_rw [hVU,hV] at HH
  have H1:(∫ x,U x^2)≤81*((∫ ξ,‖s ξ‖^2)+(∫ ξ,‖partialIter 0 2 s ξ‖^2)+(∫ ξ,‖partialIter 1 2 s ξ‖^2)):=by
    refine (integral_mono hUi hi hB).trans_eq ?_
    unfold K Q0 Q1
    rw [integral_const_mul,integral_add (f:=fun x=>‖(spectrumOfSchwartz s).inverse x‖^2+‖(spectrumOfSchwartz (partialIter 0 2 s)).inverse x‖^2) (g:=fun x=>‖(spectrumOfSchwartz (partialIter 1 2 s)).inverse x‖^2) ((hInt s).add (hInt (partialIter 0 2 s))) (hInt (partialIter 1 2 s)),
      integral_add (hInt s) (hInt (partialIter 0 2 s))]
    rw [Spectrum.energy,Spectrum.energy,Spectrum.energy]
    rfl
  exact HH.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt H1) (Real.sqrt_nonneg _))

end
end R210.Actual
