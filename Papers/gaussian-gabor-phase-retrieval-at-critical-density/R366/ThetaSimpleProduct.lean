import R366.ThetaProductPeriod
namespace R366
open Set Filter Complex
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

lemma thetaU_deriv (w:ℂ):
    HasDerivAt thetaU (2*Real.pi*I*thetaU w) w := by
  have H:=(((hasDerivAt_id w).const_mul (2*Real.pi*I)).cexp)
  simp only [id_eq] at H
  unfold thetaU
  convert H using 1 <;> ring

lemma thetaUinv_deriv (w:ℂ):
    HasDerivAt (fun w=>(thetaU w)⁻¹) (-(2*Real.pi*I)*(thetaU w)⁻¹) w := by
  have H: HasDerivAt (fun w:ℂ=>Complex.exp (-(2*Real.pi*I)*w))
      (-(2*Real.pi*I)*Complex.exp (-(2*Real.pi*I)*w)) w := by
    simpa [mul_comm] using (((hasDerivAt_id w).const_mul (-(2*Real.pi*I))).cexp)
  have E:(fun w:ℂ=>Complex.exp (-(2*Real.pi*I)*w))=fun w=>(thetaU w)⁻¹:=by
    funext z;rw [neg_mul,Complex.exp_neg,thetaU]
  have hw:=congrFun E w
  rw [E,hw] at H
  exact H

lemma thetaF_root_norm_gt {q z:ℂ} (hq:‖q‖ < 1) {n:ℕ}
    (h:1+q*(q^2)^n*z=0):1 < ‖z‖ := by
  have he:q*(q^2)^n*z=(-1:ℂ):=by linear_combination h
  have H:=congrArg norm he
  simp only [norm_mul,norm_pow,norm_neg,norm_one] at H
  have HQ:‖q‖^2 ≤ 1 := by nlinarith [norm_nonneg q]
  have Hpow:(‖q‖^2)^n ≤ 1:=pow_le_one₀ (by positivity) HQ
  by_contra! hz
  have H' : ‖q‖*(‖q‖^2)^n*‖z‖ ≤ ‖q‖:=by
    calc
      _ ≤ ‖q‖*1*1:=mul_le_mul (mul_le_mul_of_nonneg_left Hpow (norm_nonneg _)) hz (norm_nonneg _) (by positivity)
      _=_:=by ring
  linarith

lemma thetaF_opposite_nonzero {q z:ℂ} (hq:‖q‖ < 1) {n:ℕ}
    (h:1+q*(q^2)^n*z=0):thetaF q z⁻¹≠0 := by
  intro H
  obtain ⟨m,hm⟩:=(thetaF_zero_iff _ _ hq).mp H
  have H1:=thetaF_root_norm_gt hq h
  have H2:=thetaF_root_norm_gt hq hm
  rw [norm_inv] at H2
  exact (not_lt_of_ge (inv_le_one_of_one_le₀ H1.le)) H2

/-- Each actual zero of the product is simple: one and only one
factor vanishes, all others are nonzero, and the vanishing factor has
nonzero derivative. -/
theorem thetaP_simple {τ w:ℂ} (hτ:0 < τ.im) (h:thetaP τ w=0):
    deriv (thetaP τ) w≠0 := by
  let q:=thetaQ τ
  let u:=thetaU w
  have hq:‖q‖ < 1:=thetaQ_norm_lt hτ
  have hq0:q≠0:=thetaQ_ne_zero _
  have hu:u≠0:=thetaU_ne_zero _
  change thetaF q u*thetaF q u⁻¹=0 at h
  rcases mul_eq_zero.mp h with hp|hm
  · obtain ⟨n,hn⟩:=(thetaF_zero_iff _ _ hq).mp hp
    let a:=q*(q^2)^n
    have ha:a≠0:=mul_ne_zero hq0 (pow_ne_zero _ (pow_ne_zero _ hq0))
    let G(z:ℂ):=thetaAux q (some n) (thetaU z)*thetaF q (thetaU z)⁻¹
    have hG:G w≠0:=mul_ne_zero (thetaAux_omit_ne_zero hq hq0 hn) (thetaF_opposite_nonzero hq hn)
    have hGdiff:Differentiable ℂ G := by
      intro z
      exact ((thetaAux_entire q hq (some n) (thetaU z)).comp z (thetaU_deriv z).differentiableAt).mul
        ((thetaF_entire q hq ((thetaU z)⁻¹)).comp z (thetaUinv_deriv z).differentiableAt)
    have hEq:thetaP τ=fun z=>(1+a*thetaU z)*G z := by
      funext z
      unfold thetaP G a
      rw [thetaF_factor _ _ hq n]
      ring
    have hD := (((thetaU_deriv w).const_mul a).const_add 1).mul (hGdiff w).hasDerivAt
    rw [←hEq] at hD
    rw [hD.deriv]
    change 1+a*thetaU w=0 at hn
    rw [hn,zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero ha (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hu)) hG
  · obtain ⟨n,hn⟩:=(thetaF_zero_iff _ _ hq).mp hm
    let a:=q*(q^2)^n
    have ha:a≠0:=mul_ne_zero hq0 (pow_ne_zero _ (pow_ne_zero _ hq0))
    let G(z:ℂ):=thetaF q (thetaU z)*thetaAux q (some n) (thetaU z)⁻¹
    have hG:G w≠0:=mul_ne_zero
      (by simpa only [inv_inv] using thetaF_opposite_nonzero hq hn)
      (thetaAux_omit_ne_zero hq hq0 hn)
    have hGdiff:Differentiable ℂ G := by
      intro z
      have H1:DifferentiableAt ℂ (fun w=>thetaF q (thetaU w)) z := (thetaF_entire q hq (thetaU z)).comp z (thetaU_deriv z).differentiableAt
      have H2:DifferentiableAt ℂ (fun w=>thetaAux q (some n) (thetaU w)⁻¹) z :=
        DifferentiableAt.comp (g:=thetaAux q (some n)) (f:=fun w:ℂ=>(thetaU w)⁻¹) z (thetaAux_entire q hq (some n) ((thetaU z)⁻¹)) (thetaUinv_deriv z).differentiableAt
      exact H1.mul H2
    have hEq:thetaP τ=fun z=>(1+a*(thetaU z)⁻¹)*G z := by
      funext z
      unfold thetaP G a
      rw [thetaF_factor _ (thetaU z)⁻¹ hq n]
      ring
    have hD := (((thetaUinv_deriv w).const_mul a).const_add 1).mul (hGdiff w).hasDerivAt
    rw [←hEq] at hD
    rw [hD.deriv]
    change 1+a*(thetaU w)⁻¹=0 at hn
    rw [hn,zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero ha (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)) (inv_ne_zero hu))) hG

/-- An analytic function vanishing at a point has an analytic linear
factor there, without requiring the zero to have finite order. -/
theorem analytic_factor_linear {f:ℂ→ℂ} {w:ℂ} (hf:AnalyticAt ℂ f w) (h0:f w=0) :
    ∃ g:ℂ→ℂ,AnalyticAt ℂ g w ∧ ∀ᶠ z in 𝓝 w,f z=(z-w)*g z := by
  by_cases ht:analyticOrderAt f w=⊤
  · exact ⟨fun _=>0,analyticAt_const,by simpa using analyticOrderAt_eq_top.mp ht⟩
  · obtain ⟨g,hg,hg0,hEq⟩:=hf.analyticOrderAt_ne_top.mp ht
    let n:=analyticOrderNatAt f w
    have hn:n≠0 := by
      intro H
      have h:=ENat.coe_toNat_eq_self.mpr ht
      change ((n:ℕ):ℕ∞)=analyticOrderAt f w at h
      rw [H,ENat.coe_zero] at h
      exact (hf.analyticOrderAt_ne_zero.mpr h0) h.symm
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hn
    refine ⟨fun z=>(z-w)^k*g z,?_,?_⟩
    · exact ((analyticAt_id.sub analyticAt_const).pow k).mul hg
    · filter_upwards [hEq] with z hz
      change f z=(z-w)^n • g z at hz
      rw [hz,hk,pow_succ,smul_eq_mul]
      ring

lemma analytic_factor_deriv {f g:ℂ→ℂ} {w:ℂ} (hg:AnalyticAt ℂ g w)
    (h:∀ᶠ z in 𝓝 w,f z=(z-w)*g z):
    deriv f w=g w := by
  have H:=((hasDerivAt_id w).sub_const w).mul hg.differentiableAt.hasDerivAt
  have H':HasDerivAt f (g w) w := by
    have heq:f=ᶠ[𝓝 w] (fun z=>(z-w)*g z):=h
    exact (show HasDerivAt (fun z=>(z-w)*g z) (g w) w by simpa using H).congr_of_eventuallyEq heq
  exact H'.deriv

end
end R366
