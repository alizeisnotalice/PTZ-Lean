import R366.ThetaSimpleProduct
namespace R366
open Set Filter Complex
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

def thetaRatio (τ w:ℂ):ℂ :=
  if thetaP τ w=0 then deriv (theta τ) w / deriv (thetaP τ) w else theta τ w/thetaP τ w

theorem thetaRatio_entire {τ:ℂ} (hτ:0<τ.im):Differentiable ℂ (thetaRatio τ) := by
  intro w
  by_cases hp:thetaP τ w=0
  · obtain ⟨f,hf,hF⟩:=analytic_factor_linear ((theta_entire τ hτ).analyticAt w) (thetaP_zero_implies_theta_zero hτ hp)
    obtain ⟨g,hg,hG⟩:=analytic_factor_linear ((thetaP_entire hτ).analyticAt w) hp
    have hgw:g w≠0:=by rw [←analytic_factor_deriv hg hG];exact thetaP_simple hτ hp
    have hG0:∀ᶠ z in 𝓝 w,g z≠0 := hg.continuousAt.eventually_ne hgw
    have hEq:thetaRatio τ =ᶠ[𝓝 w] (fun z=>f z/g z) := by
      filter_upwards [hF,hG,hG0] with z hzF hzG hz0
      by_cases H:z=w
      · subst z
        rw [thetaRatio,if_pos hp,analytic_factor_deriv hf hF,analytic_factor_deriv hg hG]
      · have hn:z-w≠0:=sub_ne_zero.mpr H
        have hpz:thetaP τ z≠0:=by rw [hzG];exact mul_ne_zero hn hz0
        rw [thetaRatio,if_neg hpz,hzF,hzG]
        exact mul_div_mul_left _ _ hn
    exact hEq.differentiableAt_iff.mpr (hf.differentiableAt.div hg.differentiableAt hgw)
  · have hN:∀ᶠ z in 𝓝 w,thetaP τ z≠0 := (thetaP_entire hτ w).continuousAt.eventually_ne hp
    have H:thetaRatio τ=ᶠ[𝓝 w] fun z=>theta τ z/thetaP τ z:=by
      filter_upwards [hN] with z hz
      exact if_neg hz
    exact H.differentiableAt_iff.mpr ((theta_entire τ hτ w).div (thetaP_entire hτ w) hp)

lemma deriv_shift {f a:ℂ→ℂ} {b w:ℂ} (hf:Differentiable ℂ f)
    (ha:Differentiable ℂ a) (h:∀ z,f (z+b)=a z*f z) (h0:f w=0):
    deriv f (w+b)=a w*deriv f w := by
  have H1:HasDerivAt (fun z=>f (z+b)) (deriv f (w+b)) w := by
    simpa only [mul_one] using (hf (w+b)).hasDerivAt.comp w ((hasDerivAt_id w).add_const b)
  have H2:HasDerivAt (fun z=>a z*f z) (a w*deriv f w) w := by
    simpa [h0] using (ha w).hasDerivAt.mul (hf w).hasDerivAt
  rw [show (fun z=>f (z+b))=(fun z=>a z*f z) from funext h] at H1
  exact H1.unique H2

/-- Both exact quasi-periods disappear in the ratio, including at removable roots. -/
lemma thetaRatio_period {τ b:ℂ} (hτ:0<τ.im) (a:ℂ→ℂ)
    (ha:Differentiable ℂ a) (ha0:∀ z,a z≠0)
    (hf:∀ z,theta τ (z+b)=a z*theta τ z)
    (hg:∀ z,thetaP τ (z+b)=a z*thetaP τ z) (w:ℂ):
    thetaRatio τ (w+b)=thetaRatio τ w := by
  by_cases hp:thetaP τ w=0
  · have hp':thetaP τ (w+b)=0:=by rw [hg,hp,mul_zero]
    have ht:=thetaP_zero_implies_theta_zero hτ hp
    rw [thetaRatio,if_pos hp',thetaRatio,if_pos hp,
      deriv_shift (theta_entire τ hτ) ha hf ht,deriv_shift (thetaP_entire hτ) ha hg hp]
    exact mul_div_mul_left _ _ (ha0 w)
  · have hp':thetaP τ (w+b)≠0:=by rw [hg];exact mul_ne_zero (ha0 _) hp
    rw [thetaRatio,if_neg hp',thetaRatio,if_neg hp,hf,hg]
    exact mul_div_mul_left _ _ (ha0 w)

lemma thetaRatio_add_one {τ:ℂ} (hτ:0<τ.im) (w:ℂ):thetaRatio τ (w+1)=thetaRatio τ w := by
  apply thetaRatio_period hτ (fun _=>1) (differentiable_const 1) (fun _=>one_ne_zero)
  · simpa only [one_mul] using theta_add_one τ
  · simpa only [one_mul] using thetaP_add_one τ

lemma thetaRatio_add_tau {τ:ℂ} (hτ:0<τ.im) (w:ℂ):thetaRatio τ (w+τ)=thetaRatio τ w := by
  apply thetaRatio_period hτ (fun z=>Complex.exp (-Real.pi*I*τ-2*Real.pi*I*z)) (by fun_prop)
    (fun z=>Complex.exp_ne_zero _) (theta_add_tau τ) (thetaP_add_tau hτ)

lemma int_period {f:ℂ→ℂ} {b:ℂ} (h:∀ w,f (w+b)=f w) (w:ℂ) (n:ℤ):
    f (w+(n:ℂ)*b)=f w := by
  induction n using Int.induction_on with
  | hz => simp
  | hp n ih =>
    push_cast at ih ⊢
    rw [show w+((n:ℂ)+1)*b=w+(n:ℂ)*b+b by ring,h,ih]
  | hn n ih =>
    push_cast at ih ⊢
    have H:=h (w+(-(n:ℂ)-1)*b)
    rw [show w+(-(n:ℂ)-1)*b+b=w+ -(n:ℂ)*b by ring,ih] at H
    exact H.symm

/-- Boundedness of the entire ratio follows from real coordinates on a compact period parallelogram. -/
theorem thetaRatio_bounded {τ:ℂ} (hτ:0<τ.im):Bornology.IsBounded (range (thetaRatio τ)) := by
  let B: Set (ℝ×ℝ):=Icc 0 1 ×ˢ Icc 0 1
  let L (p:ℝ×ℝ):ℂ := p.1+p.2*τ
  have hL:Continuous L:=by unfold L;fun_prop
  have hB:IsCompact B:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩:= (hB.image hL).exists_bound_of_continuousOn (thetaRatio_entire hτ).continuous.continuousOn
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨C,?_⟩
  rintro _ ⟨w,rfl⟩
  let y:= w.im/τ.im
  let x:= w.re-y*τ.re
  let m:ℤ:=⌊x⌋
  let n:ℤ:=⌊y⌋
  let p:ℝ×ℝ:=(x-m,y-n)
  have hp:p∈B := by
    change (x-(m:ℝ) ∈ Icc 0 1) ∧ (y-(n:ℝ) ∈ Icc 0 1)
    exact ⟨⟨sub_nonneg.mpr (Int.floor_le x),by linarith [Int.lt_floor_add_one x]⟩,
      ⟨sub_nonneg.mpr (Int.floor_le y),by linarith [Int.lt_floor_add_one y]⟩⟩
  have he:w=L p+(m:ℂ)+(n:ℂ)*τ := by
    apply Complex.ext
    · dsimp [L,p,x,y]
      simp only [map_sub,ofReal_re,add_re,mul_re,ofReal_im,zero_mul,sub_zero,intCast_re,intCast_im]
      ring
    · dsimp [L,p,x,y]
      simp only [map_sub,ofReal_im,add_im,mul_im,ofReal_re,zero_mul,zero_add,intCast_im,intCast_re,add_zero]
      field_simp [ne_of_gt hτ]
      ring
  have H1:=int_period (thetaRatio_add_tau hτ) (L p+(m:ℂ)) n
  have H2:=int_period (thetaRatio_add_one hτ) (L p) m
  rw [mul_one] at H2
  rw [he,H1,H2]
  exact hC _ ⟨p,hp,rfl⟩

theorem theta_product_constant {τ:ℂ} (hτ:0<τ.im):
    ∃ c:ℂ,∀ w,theta τ w=c*thetaP τ w := by
  obtain ⟨c,hc⟩ := (thetaRatio_entire hτ).exists_const_forall_eq_of_bounded (thetaRatio_bounded hτ)
  refine ⟨c,fun w=>?_⟩
  by_cases hp:thetaP τ w=0
  · rw [thetaP_zero_implies_theta_zero hτ hp,hp,mul_zero]
  · have H:=hc w
    rw [thetaRatio,if_neg hp] at H
    exact (div_eq_iff hp).mp H

end
end R366
