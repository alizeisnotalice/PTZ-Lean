import R248.ActualPosteriorBounds

/-! Actual one-variable weighted adjoint energy identity. First prove a
general analytic identity by genuine global integration by parts, then
instantiate all hypotheses using the true interval heat posterior. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem weighted_derivative_energy_identity
    (w w1 w2 m m1:ℝ→ℝ) (hw:∀ x,0<w x)
    (hW1:∀ x,HasDerivAt w1 (w2 x) x) (hm:∀ x,HasDerivAt m (m1 x) x)
    (hA:Integrable (fun x=>w x*(m1 x)^2))
    (hB:Integrable (fun x=>2*m x*m1 x*w1 x))
    (hC:Integrable (fun x=>(w1 x)^2/w x*(m x)^2))
    (hD:Integrable (fun x=>(m x)^2*w2 x))
    (hP:Integrable (fun x=>(m x)^2*w1 x)):
    (∫ x,(w1 x*m x+w x*m1 x)^2/w x)=
      (∫ x,w x*(m1 x)^2)+∫ x,((w1 x)^2/w x-w2 x)*(m x)^2:=by
  have IBP:=integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=fun x=>(m x)^2) (u':=fun x=>2*m x*m1 x)
    (v:=w1) (v':=w2)
    (fun x=>by convert (hm x).pow 2 using 1;ring) hW1 hD hB hP
  change (∫ x,m x^2*w2 x)= -∫ x,2*m x*m1 x*w1 x at IBP
  have he:(fun x=>(w1 x*m x+w x*m1 x)^2/w x)=
      (fun x=>w x*(m1 x)^2+2*m x*m1 x*w1 x+(w1 x)^2/w x*(m x)^2):=by
    funext x;field_simp [(hw x).ne'];ring
  have he2:(fun x=>((w1 x)^2/w x-w2 x)*(m x)^2)=
      (fun x=>(w1 x)^2/w x*(m x)^2-(m x)^2*w2 x):=by
    funext x;ring
  have hAB:Integrable (fun x=>w x*(m1 x)^2+2*m x*m1 x*w1 x):=hA.add hB
  rw [he,he2,integral_add hAB hC,integral_add hA hB,integral_sub hC hD,IBP]
  ring

theorem intervalPosterior_curvature_energy {t:ℝ} (ht:0<t) {q:ℝ→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,|q y|≤M):
    Integrable (fun x=>intervalW t x*posteriorCurvature t x*(intervalPosterior t q x)^2) ∧
    (∫ x,intervalW t x*posteriorCurvature t x*(intervalPosterior t q x)^2)≤
      ∫ x,(intervalHeatGradReal t q x)^2/intervalW t x:=by
  let w:=intervalW t
  let w1:=intervalW1 t
  let w2:=intervalW2 t
  let m:=intervalPosterior t q
  let m1:=intervalPosteriorDeriv t q
  let K:=1+M+M/t+1/(2*t)
  let S:ℝ→ℝ:=fun x=>1+|x|
  let E:ℝ→ℝ:=fun x=>w x*(S x)^2
  have hK:1≤K:=by dsimp [K];linarith [div_nonneg hM ht.le,div_pos zero_lt_one (show 0<2*t by positivity)]
  have hK0:0<K:=by linarith
  have hMK:M≤K:=by dsimp [K];linarith [div_nonneg hM ht.le,div_pos zero_lt_one (show 0<2*t by positivity)]
  have hMt:M/t≤K:=by dsimp [K];linarith [div_pos zero_lt_one (show 0<2*t by positivity)]
  have hKt:1/(2*t)≤K:=by dsimp [K];linarith [div_nonneg hM ht.le]
  have hS:∀ x,1≤S x:=fun x=>le_add_of_nonneg_right (abs_nonneg _)
  have hS0:∀ x,0≤S x:=fun x=>(zero_le_one:0≤(1:ℝ)).trans (hS x)
  have hw:∀ x,0<w x:=intervalW_pos ht
  have hm:∀ x,HasDerivAt m (m1 x) x:=intervalPosterior_hasDerivAt ht hq hM hbd
  have hW:Continuous w:=continuous_iff_continuousAt.mpr fun x=>(intervalW_hasDerivAt ht x).continuousAt
  have hW1:Continuous w1:=continuous_iff_continuousAt.mpr fun x=>(intervalW1_hasDerivAt ht x).continuousAt
  have hM0:Continuous m:=continuous_iff_continuousAt.mpr fun x=>(hm x).continuousAt
  have hM1:Measurable m1:=by
    rw [←show deriv m=m1 from funext fun x=>(hm x).deriv]
    exact measurable_deriv _
  have hW2:Measurable w2:=by
    rw [←show deriv w1=w2 from funext fun x=>(intervalW1_hasDerivAt ht x).deriv]
    exact measurable_deriv _
  have hE:Integrable E:=intervalW_poly_integrable ht
  have hmBd:∀ x,|m x|≤K:=fun x=>(intervalPosterior_abs_le ht hq hM hbd x).trans hMK
  have hm1Bd:∀ x,|m1 x|≤K*S x:=fun x=>by
    have h:=intervalPosteriorDeriv_abs_le ht hq hM hbd x
    have H:M*(1+|x|)/t=M/t*S x:=by dsimp [S];ring
    rw [H] at h
    exact h.trans (mul_le_mul_of_nonneg_right hMt (hS0 x))
  have hScore:∀ x,|intervalScore t x|≤K*S x:=fun x=>by
    have H:=intervalScore_abs_le ht x
    rw [show (1+|x|)/(2*t)=1/(2*t)*S x by dsimp [S];ring] at H
    exact H.trans (mul_le_mul_of_nonneg_right hKt (hS0 x))
  have hw1Bd:∀ x,|w1 x|≤w x*K*S x:=by
    intro x
    change |w x*intervalScore t x|≤_
    rw [abs_mul,abs_of_pos (hw x),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hScore x) (hw x).le
  have hw2Bd:∀ x,|w2 x|≤2*K^2*E x:=by
    intro x
    change |w x*((intervalScore t x)^2-posteriorCurvature t x)|≤_
    rw [abs_mul,abs_of_pos (hw x)]
    have hsc:(intervalScore t x)^2≤(K*S x)^2:=by
      rw [←sq_abs (intervalScore t x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hScore x) 2
    have hk:|posteriorCurvature t x|≤K:=by
      rw [abs_of_nonneg (posteriorCurvature_nonneg ht x)]
      exact (posteriorCurvature_le ht x).trans hKt
    calc
      _≤w x*(|(intervalScore t x)^2|+|posteriorCurvature t x|):=mul_le_mul_of_nonneg_left (abs_sub _ _) (hw x).le
      _≤w x*((K*S x)^2+K):=by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (add_le_add hsc hk) (hw x).le
      _≤w x*((K*S x)^2+(K*S x)^2):=by
        apply mul_le_mul_of_nonneg_left (add_le_add_left _ _) (hw x).le
        have HH:K≤K*S x:=le_mul_of_one_le_right hK0.le (hS x)
        have KK:1≤K*S x:=hK.trans HH
        exact HH.trans (by nlinarith [sq_nonneg (K*S x-1)])
      _=_:=by dsimp [E];ring
  have hBound:∀ {f:ℝ→ℝ},Measurable f→(∀ x,|f x|≤2*K^4*E x)→Integrable f:=by
    intro f hf hbd2
    apply (hE.const_mul (2*K^4)).mono' hf.aestronglyMeasurable
    exact Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hbd2 x
  have hA:Integrable (fun x=>w x*(m1 x)^2):=by
    apply hBound (hW.measurable.mul (hM1.pow_const (2:ℕ)))
    intro x
    rw [abs_mul,abs_of_pos (hw x),abs_pow]
    have H:=pow_le_pow_left₀ (abs_nonneg _) (hm1Bd x) 2
    calc
      _≤w x*(K*S x)^2:=mul_le_mul_of_nonneg_left H (hw x).le
      _=K^2*E x:=by dsimp [E];ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw x).le (sq_nonneg _))
        nlinarith [sq_nonneg (K^2-1),pow_le_pow_left₀ zero_le_one hK 2]
  have hB:Integrable (fun x=>2*m x*m1 x*w1 x):=by
    apply hBound (((measurable_const.mul hM0.measurable).mul hM1).mul hW1.measurable)
    intro x
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _≤2*K*(K*S x)*(w x*K*S x):=by
        apply mul_le_mul
        · apply mul_le_mul (mul_le_mul_of_nonneg_left (hmBd x) (by norm_num)) (hm1Bd x) (abs_nonneg _) (by positivity)
        · exact hw1Bd x
        · exact abs_nonneg _
        · exact mul_nonneg (mul_nonneg (by norm_num) hK0.le) (mul_nonneg hK0.le (hS0 x))
      _=2*K^3*E x:=by dsimp [E];ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw x).le (sq_nonneg _))
        have H : K^3 ≤ K^4:=calc
          K^3≤K^3*K:=le_mul_of_one_le_right (pow_nonneg hK0.le 3) hK
          _=K^4:=(pow_succ K 3).symm
        linarith [H,pow_nonneg hK0.le 4]
  have hC:Integrable (fun x=>(w1 x)^2/w x*(m x)^2):=by
    apply hBound (((hW1.measurable.pow_const (2:ℕ)).div hW.measurable).mul (hM0.measurable.pow_const (2:ℕ)))
    intro x
    have H: (w1 x)^2/w x=w x*(intervalScore t x)^2:=by
      change (w x*intervalScore t x)^2/w x=_
      field_simp [(hw x).ne'];ring
    rw [H,abs_mul,abs_mul,abs_of_pos (hw x),abs_pow,abs_pow]
    calc
      _≤w x*(K*S x)^2*K^2:=by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hScore x) 2) (hw x).le
        · exact pow_le_pow_left₀ (abs_nonneg _) (hmBd x) 2
        · exact sq_nonneg _
        · exact mul_nonneg (hw x).le (sq_nonneg _)
      _=K^4*E x:=by dsimp [E];ring
      _≤_:=by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hK0.le _) (mul_nonneg (hw x).le (sq_nonneg _))) (by norm_num)
  have hD:Integrable (fun x=>(m x)^2*w2 x):=by
    apply hBound ((hM0.measurable.pow_const (2:ℕ)).mul hW2)
    intro x
    rw [abs_mul,abs_pow]
    calc
      _≤K^2*(2*K^2*E x):=by
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hmBd x) 2) (hw2Bd x) (abs_nonneg _) (sq_nonneg _)
      _=_:=by ring
  have hP:Integrable (fun x=>(m x)^2*w1 x):=by
    apply hBound ((hM0.measurable.pow_const (2:ℕ)).mul hW1.measurable)
    intro x
    rw [abs_mul,abs_pow]
    calc
      _≤K^2*(w x*K*S x):=by
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hmBd x) 2) (hw1Bd x) (abs_nonneg _) (sq_nonneg _)
      _≤K^2*(w x*K*(S x)^2):=by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw x).le hK0.le)
        nlinarith [hS x, sq_nonneg (S x-1)]
      _=K^3*E x:=by dsimp [E];ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw x).le (sq_nonneg _))
        have H : K^3 ≤ K^4:=calc
          K^3≤K^3*K:=le_mul_of_one_le_right (pow_nonneg hK0.le 3) hK
          _=K^4:=(pow_succ K 3).symm
        linarith [H,pow_nonneg hK0.le 4]
  have H:=weighted_derivative_energy_identity w w1 w2 m m1 hw (intervalW1_hasDerivAt ht) hm hA hB hC hD hP
  have hCurv:∀ x,((w1 x)^2/w x-w2 x)*(m x)^2=w x*posteriorCurvature t x*m x^2:=by
    intro x
    rw [show (w1 x)^2/w x-w2 x=w x*posteriorCurvature t x from intervalW2_ident t x ht]
  refine ⟨?_,?_⟩
  · apply (hC.sub hD).congr
    exact Eventually.of_forall fun x=>by
      change (w1 x)^2/w x*(m x)^2-(m x)^2*w2 x=w x*posteriorCurvature t x*m x^2
      rw [←hCurv];ring
  · have hHe:∀ x,w1 x*m x+w x*m1 x=intervalHeatGradReal t q x:=fun x=>intervalPosterior_grad_product t x ht q
    simp_rw [hHe,hCurv] at H
    rw [H]
    change (∫ x,w x*posteriorCurvature t x*m x^2)≤(∫ x,w x*m1 x^2)+∫ x,w x*posteriorCurvature t x*m x^2
    exact le_add_of_nonneg_left (integral_nonneg fun x=>mul_nonneg (hw x).le (sq_nonneg _))

end
end R248.Actual
