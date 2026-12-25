import R210.ActualKernelSobolev
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

lemma specPartial_sum {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ) (i:Fin 2) (k:ℕ):
    partialIter i k (∑ j,c j • s j)=∑ j,c j • partialIter i k (s j):=by
  induction k with
  | zero=>simp [partialIter]
  | succ k ih=>simp [partialIter,specPartial,ih,map_sum]

lemma schwartz_sum_eval {ι:Type*} (U:Finset ι) (s:ι→𝓢(Plane,ℂ)) (x:Plane):
    (∑ j∈U,s j) x=∑ j∈U,s j x:=by
  classical
  induction U using Finset.induction_on with
  | empty=>simp
  | insert j U hj ih=>rw [sum_insert hj,sum_insert hj,SchwartzMap.add_apply,ih]

lemma schwartz_weighted_energy {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ)
    {R:ℝ} (hR:∀ ξ,((univ.filter fun j=>s j ξ≠0).card:ℝ)≤R)
    {B:ℝ} (hB:∀ j,(∫ ξ,‖s j ξ‖^2)≤B) :
    (∫ ξ,‖(∑ j,c j • s j) ξ‖^2)≤R*B*(∑ j,‖c j‖^2):=by
  let S:ι→Spectrum:=fun j=>spectrumOfSchwartz (c j • s j)
  have hS:∀ ξ,((univ.filter fun j=>S j ξ≠0).card:ℝ)≤R:=by
    intro ξ
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hR ξ)
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro h
    apply (mem_filter.mp hj).2
    change c j*(s j ξ)=0
    rw [h,mul_zero]
  have H:=finite_spectral_sum_cs S R hS
  rw [Spectrum.energy] at H
  simp_rw [Spectrum.energy] at H
  have he:∀ ξ,(sumSpectrum S ξ)= (∑ j,c j • s j) ξ:=by
    intro ξ
    simp [sumSpectrum,S,spectrumOfSchwartz,schwartz_sum_eval,smul_eq_mul]
  simp_rw [he] at H
  refine H.trans ?_
  have HH:∑ j,∫ x,‖S j x‖^2≤B*∑ j,‖c j‖^2:=by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    change (∫ x,‖c j*s j x‖^2)≤_
    simp_rw [norm_mul,mul_pow]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hB j) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hR0:0≤R:=(Nat.cast_nonneg _).trans (hR (0:Plane))
  exact (mul_le_mul_of_nonneg_left HH hR0).trans_eq (by ring)

lemma weighted_inverse_sum {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ) (x:Plane):
    (spectrumOfSchwartz (∑ j,c j • s j)).inverse x=∑ j,c j*(spectrumOfSchwartz (s j)).inverse x:=by
  unfold Spectrum.inverse
  change 𝓕⁻ (⇑(∑ j,c j • s j)) x=_
  simp_rw [Real.fourierIntegralInv_eq']
  have he:∀ ξ:Plane,Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • (∑ j,c j • s j) ξ=
      ∑ j,c j*(Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • s j ξ):=by
    intro ξ;rw [schwartz_sum_eval,smul_sum]
    apply sum_congr rfl;intro j hj;simp [smul_eq_mul];ring
  simp_rw [he]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
    rfl
  · intro j hj
    apply (s j).integrable.norm.const_mul ‖c j‖ |>.mono' (by
      exact (measurable_const.mul ((show Continuous (fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)) from by fun_prop).measurable.smul (s j).continuous.measurable)).aestronglyMeasurable)
    filter_upwards with ξ
    simp [norm_mul,norm_smul,Complex.norm_exp]

/-- True uniform L¹ norm of arbitrary l²-normalized linear combinations
of actual spectra with bounded overlap and bounded derivative energy.
This is the endpoint square-multiplier Bessel mechanism. -/
theorem actual_kernel_bessel {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ))
    {R B:ℝ} (hB0:0≤B)
    (hO:∀ ξ,((univ.filter fun j=>s j ξ≠0).card:ℝ)≤R)
    (hD:∀ i:Fin 2,∀ ξ,((univ.filter fun j=>partialIter i 2 (s j) ξ≠0).card:ℝ)≤R)
    (hB:∀ j,(∫ ξ,‖s j ξ‖^2)≤B)
    (hBD:∀ i:Fin 2,∀ j,(∫ ξ,‖partialIter i 2 (s j) ξ‖^2)≤B)
    (c:ι→ℂ) (hc:∑ j,‖c j‖^2≤1):
    (∫ x,‖∑ j,c j*(spectrumOfSchwartz (s j)).inverse x‖)≤
      Real.sqrt (∫ x,weightMoment x)*Real.sqrt (243*R*B):=by
  let t:=∑ j,c j • s j
  have hR0:0≤R:=(Nat.cast_nonneg _).trans (hO (0:Plane))
  have H0:=schwartz_weighted_energy s c hO hB
  have H1:=schwartz_weighted_energy (fun j=>partialIter 0 2 (s j)) c (hD 0) (hBD 0)
  have H2:=schwartz_weighted_energy (fun j=>partialIter 1 2 (s j)) c (hD 1) (hBD 1)
  have HD (i:Fin 2):partialIter i 2 t=∑ j,c j • partialIter i 2 (s j):=specPartial_sum s c i 2
  have HT:81*((∫ ξ,‖t ξ‖^2)+(∫ ξ,‖partialIter 0 2 t ξ‖^2)+(∫ ξ,‖partialIter 1 2 t ξ‖^2))≤243*R*B:=by
    rw [HD,HD]
    have Hmax:R*B*(∑ j,‖c j‖^2)≤R*B:=by simpa using mul_le_mul_of_nonneg_left hc (mul_nonneg hR0 hB0)
    have A:=H0.trans Hmax
    have B':=H1.trans Hmax
    have C':=H2.trans Hmax
    change (∫ ξ,‖t ξ‖^2)≤R*B at A
    linarith
  have H:=actual_kernel_sobolev t
  simp_rw [t,weighted_inverse_sum] at H
  exact H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt HT) (Real.sqrt_nonneg _))

end
end R210.Actual
