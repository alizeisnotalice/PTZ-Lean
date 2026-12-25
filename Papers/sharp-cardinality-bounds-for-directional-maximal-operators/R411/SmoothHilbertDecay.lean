import R411.SmoothHilbertKernel
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Two exact integrations by parts at every nonzero physical frequency.
The leading coefficient only uses the kernel's unit mass and the cutoff
vanishing at 1; all derivatives used are actual classical derivatives. -/
theorem smoothHilbert_two_IBP (P : ActualPositiveBandlimitedKernel) (t : ℝ) (ht : t≠0) :
    actualSmoothHilbertUnit P t=
    Complex.ofReal (1/(Real.pi*t)+
      2*((deriv (actualSmoothPhiReal P) 1)*Real.sin (2*Real.pi*t)-
        ∫ s in (0:ℝ)..1,deriv (deriv (actualSmoothPhiReal P)) s*Real.sin (2*Real.pi*t*s)) /
          (2*Real.pi*t)^2) := by
  let φ := actualSmoothPhiReal P
  let c := 2*Real.pi*t
  have hc : c≠0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := Complex.reCLM.contDiff.comp (actualSmoothPhi P).smooth'
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2
  have Hφ (s : ℝ) : HasDerivAt φ (deriv φ s) s :=
    ((contDiff_infty_iff_deriv.mp hφ).1 s).hasDerivAt
  have Hφ' (s : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    ((contDiff_infty_iff_deriv.mp hφ').1 s).hasDerivAt
  have hcS (s : ℝ) : HasDerivAt (fun x=>Real.sin (c*x)/c) (Real.cos (c*s)) s := by
    have H := (((Real.hasDerivAt_sin (c*s)).comp s ((hasDerivAt_id s).const_mul c)).div_const c)
    simpa only [Function.comp_apply,id_eq,mul_one,mul_div_cancel_right₀ _ hc] using H
  have hcC (s : ℝ) : HasDerivAt (fun x=>-Real.cos (c*x)/c) (Real.sin (c*s)) s := by
    have H := ((((Real.hasDerivAt_cos (c*s)).comp s ((hasDerivAt_id s).const_mul c))).neg.div_const c)
    simpa only [Function.comp_apply,id_eq,mul_one,neg_mul,neg_neg,mul_div_cancel_right₀ _ hc] using H
  have h₀ : φ 0=1 := by unfold φ actualSmoothPhiReal; rw [actualSmoothPhi_zero]; norm_num
  have h₁ : φ 1=0 := by unfold φ actualSmoothPhiReal; rw [actualSmoothPhi_one]; norm_num
  have H1 : (∫ s in (0:ℝ)..1,φ s*Real.sin (c*s))=
      1/c+(1/c)*(∫ s in (0:ℝ)..1,deriv φ s*Real.cos (c*s)) := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a:=0) (b:=1) (u:=φ) (u':=deriv φ) (v:=fun s=>-Real.cos (c*s)/c) (v':=fun s=>Real.sin (c*s))
      (fun s _=>Hφ s) (fun s _=>hcC s) (hφ'.continuous.intervalIntegrable 0 1)
      ((show Continuous (fun s : ℝ=>Real.sin (c*s)) by fun_prop).intervalIntegrable 0 1)
    rw [H,h₀,h₁]
    simp only [mul_zero,zero_mul,mul_one,Real.cos_zero,one_mul]
    simp_rw [show ∀ s : ℝ,deriv φ s*(-Real.cos (c*s)/c)= -(1/c)*(deriv φ s*Real.cos (c*s)) by intro s; ring]
    rw [intervalIntegral.integral_const_mul]
    ring
  have H2 : (∫ s in (0:ℝ)..1,deriv φ s*Real.cos (c*s))=
      (deriv φ 1*Real.sin c-(∫ s in (0:ℝ)..1,deriv (deriv φ) s*Real.sin (c*s)))/c := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a:=0) (b:=1) (u:=deriv φ) (u':=deriv (deriv φ)) (v:=fun s=>Real.sin (c*s)/c) (v':=fun s=>Real.cos (c*s))
      (fun s _=>Hφ' s) (fun s _=>hcS s) ((contDiff_infty_iff_deriv.mp hφ').2.continuous.intervalIntegrable 0 1)
      ((show Continuous (fun s : ℝ=>Real.cos (c*s)) by fun_prop).intervalIntegrable 0 1)
    rw [H]
    simp only [mul_one,mul_zero,Real.sin_zero,zero_div,mul_zero,sub_zero]
    simp_rw [show ∀ s : ℝ,deriv (deriv φ) s*(Real.sin (c*s)/c)=(deriv (deriv φ) s*Real.sin (c*s))/c by intro s; ring]
    rw [intervalIntegral.integral_div]
    ring
  unfold actualSmoothHilbertUnit
  change Complex.ofReal (2*(∫ s in (0:ℝ)..1,φ s*Real.sin (c*s)))=_
  rw [H1,H2]
  apply congrArg Complex.ofReal
  unfold c φ
  field_simp [Real.pi_ne_zero,ht]
  ring

/-- The exact 1/(πt) tail with an O(t^{-2}) bound for the genuinely
defined Hilbert kernel, obtained from the preceding Fourier proof. -/
theorem smoothHilbert_tail_decay (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,t≠0→
        ‖actualSmoothHilbertUnit P t-Complex.ofReal (1/(Real.pi*t))‖≤C/t^2 := by
  let φ := actualSmoothPhiReal P
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := Complex.reCLM.contDiff.comp (actualSmoothPhi P).smooth'
  have hφ'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image
    hφ''.continuous.norm.continuousOn
  let K := max M 0
  let C := 1+2*(|deriv φ 1|+K)/(2*Real.pi)^2
  have hK : 0≤K := le_max_right _ _
  refine ⟨C,by unfold C; positivity,?_⟩
  intro t ht
  rw [smoothHilbert_two_IBP P t ht,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |1/(Real.pi*t)+2*(deriv φ 1*Real.sin (2*Real.pi*t)-
        ∫ s in (0:ℝ)..1,deriv (deriv φ) s*Real.sin (2*Real.pi*t*s))/(2*Real.pi*t)^2-
        1/(Real.pi*t)|≤_
  rw [add_sub_cancel_left,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (sq_nonneg (2*Real.pi*t))]
  have HI : |∫ s in (0:ℝ)..1,deriv (deriv φ) s*Real.sin (2*Real.pi*t*s)|≤K := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1) (C:=K) (f:=fun s=>deriv (deriv φ) s*Real.sin (2*Real.pi*t*s)) (fun s hs=>?_ )
    · simpa [Real.norm_eq_abs] using H
    · rw [Real.norm_eq_abs,abs_mul]
      have hs' : s∈Icc (0:ℝ) 1 := by
        have hh := hs
        rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hh
        exact ⟨hh.1.le,hh.2⟩
      have HH : |deriv (deriv φ) s|≤K := by
        rw [← Real.norm_eq_abs]
        exact (hM ⟨s,hs',rfl⟩).trans (le_max_left _ _)
      have Hsin : |Real.sin (2*Real.pi*t*s)|≤1 := Real.abs_sin_le_one _
      nlinarith [mul_le_mul_of_nonneg_left Hsin (abs_nonneg (deriv (deriv φ) s))]
  have HN : |deriv φ 1*Real.sin (2*Real.pi*t)-
      ∫ s in (0:ℝ)..1,deriv (deriv φ) s*Real.sin (2*Real.pi*t*s)|≤|deriv φ 1|+K := by
    refine (abs_sub _ _).trans (add_le_add ?_ HI)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  calc
    _ ≤ 2*(|deriv φ 1|+K)/(2*Real.pi*t)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HN (by norm_num)) (sq_nonneg _)
    _ = (2*(|deriv φ 1|+K)/(2*Real.pi)^2)/t^2 := by field_simp [Real.pi_ne_zero,ht] <;> ring <;> simp
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (sq_nonneg _); unfold C; linarith

end
end R411
