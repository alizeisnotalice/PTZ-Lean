import R366.ThetaProduct
namespace R366
open Set Filter Complex
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2100000

def thetaU (w:ℂ):ℂ:=Complex.exp (2*Real.pi*Complex.I*w)
def thetaP (τ w:ℂ):ℂ:=thetaF (thetaQ τ) (thetaU w)*thetaF (thetaQ τ) (thetaU w)⁻¹

lemma thetaU_ne_zero (w:ℂ):thetaU w≠0:=Complex.exp_ne_zero _
lemma thetaU_add_one (w:ℂ):thetaU (w+1)=thetaU w := by
  unfold thetaU
  rw [show 2*Real.pi*I*(w+1)=2*Real.pi*I*w+2*Real.pi*I by ring,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

lemma thetaU_add_tau (τ w:ℂ):thetaU (w+τ)=thetaQ τ^2*thetaU w := by
  unfold thetaU thetaQ
  rw [pow_two,←Complex.exp_add,←Complex.exp_add]
  congr 1;ring

theorem thetaP_entire {τ:ℂ} (hτ:0 < τ.im):Differentiable ℂ (thetaP τ) := by
  have H:=thetaF_entire (thetaQ τ) (thetaQ_norm_lt hτ)
  intro w
  apply DifferentiableAt.mul
  · exact (H (thetaU w)).comp w (by unfold thetaU;fun_prop)
  · exact (H ((thetaU w)⁻¹)).comp w ((show DifferentiableAt ℂ thetaU w by unfold thetaU;fun_prop).inv (thetaU_ne_zero w))

lemma thetaP_add_one (τ w:ℂ):thetaP τ (w+1)=thetaP τ w:=by simp [thetaP,thetaU_add_one]

lemma thetaP_add_tau {τ:ℂ} (hτ:0 < τ.im) (w:ℂ) :
    thetaP τ (w+τ)=Complex.exp (-Real.pi*I*τ-2*Real.pi*I*w)*thetaP τ w := by
  let q:=thetaQ τ
  let u:=thetaU w
  have hq:‖q‖ < 1:=thetaQ_norm_lt hτ
  have hq0:q≠0:=thetaQ_ne_zero _
  have hu:u≠0:=thetaU_ne_zero _
  have he:Complex.exp (-Real.pi*I*τ-2*Real.pi*I*w)=(q*u)⁻¹ := by
    dsimp[q,u,thetaQ,thetaU]
    rw [←Complex.exp_add,←Complex.exp_neg]
    congr 1;ring
  have hShift:thetaF q u=(1+q*u)*thetaF q (q^2*u):=thetaF_shift q u hq
  have hShift' := thetaF_shift q ((q^2*u)⁻¹) hq
  have hQ1:q^2*(q^2*u)⁻¹=u⁻¹:=by field_simp [hq0,hu]
  rw [hQ1] at hShift'
  have hRat:1+q*(q^2*u)⁻¹=(q*u)⁻¹*(1+q*u):=by field_simp [hq0,hu];ring
  rw [hRat] at hShift'
  unfold thetaP
  rw [thetaU_add_tau,he]
  change thetaF q (q^2*u)*thetaF q ((q^2*u)⁻¹)=(q*u)⁻¹*(thetaF q u*thetaF q u⁻¹)
  rw [hShift',hShift]
  ring

lemma thetaCoeff_exp (τ:ℂ) (n:ℕ):
    thetaQ τ*(thetaQ τ^2)^n=Complex.exp (Real.pi*I*τ*(2*(n:ℂ)+1)) := by
  unfold thetaQ
  rw [←pow_mul,←Complex.exp_nat_mul,←Complex.exp_add]
  push_cast
  congr 1;ring

/-- Every product zero is an actual half-period translate. -/
theorem thetaP_zero_to_lattice {τ w:ℂ} (hτ:0 < τ.im) (h:thetaP τ w=0) :
    ∃ m n:ℤ,w=(1+τ)/2+(m:ℂ)+(n:ℂ)*τ := by
  have hq:=thetaQ_norm_lt hτ
  unfold thetaP at h
  rcases mul_eq_zero.mp h with h|h
  · obtain ⟨n,hn⟩:=(thetaF_zero_iff _ _ hq).mp h
    rw [thetaCoeff_exp,thetaU,←Complex.exp_add] at hn
    have hE:Complex.exp (Real.pi*I*τ*(2*(n:ℂ)+1)+2*Real.pi*I*w)=Complex.exp (Real.pi*I):=by
      rw [Complex.exp_pi_mul_I]
      linear_combination hn
    obtain ⟨m,hm⟩:=Complex.exp_eq_exp_iff_exists_int.mp hE
    refine ⟨m,-((n:ℤ)+1),?_⟩
    push_cast
    have hfac:(2*Real.pi*I:ℂ)≠0:=by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    apply mul_left_cancel₀ hfac
    linear_combination hm
  · obtain ⟨n,hn⟩:=(thetaF_zero_iff _ _ hq).mp h
    rw [thetaCoeff_exp,thetaU,←Complex.exp_neg,←Complex.exp_add] at hn
    have hE:Complex.exp (Real.pi*I*τ*(2*(n:ℂ)+1)-(2*Real.pi*I*w))=Complex.exp (Real.pi*I):=by
      rw [Complex.exp_pi_mul_I]
      linear_combination hn
    obtain ⟨m,hm⟩:=Complex.exp_eq_exp_iff_exists_int.mp hE
    refine ⟨-m-1,(n:ℤ),?_⟩
    push_cast
    have hfac:(2*Real.pi*I:ℂ)≠0:=by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    apply mul_left_cancel₀ hfac
    linear_combination -hm

lemma theta_zero_add_int (τ w:ℂ) (hw:theta τ w=0) (m:ℤ) :
    theta τ (w+m)=0 := by
  induction m using Int.induction_on with
  | hz => simpa using hw
  | hp m hm =>
    push_cast at hm ⊢
    rw [show w+((m:ℂ)+1)=w+(m:ℂ)+1 by ring,theta_add_one]
    exact hm
  | hn m hm =>
    push_cast at hm ⊢
    have H:=theta_add_one τ (w-(m:ℂ)-1)
    rw [show w-(m:ℂ)-1+1=w+ -(m:ℂ) by ring,hm] at H
    convert H.symm using 1 <;> ring

lemma theta_zero_add_int_tau (τ w:ℂ) (hw:theta τ w=0) (m:ℤ):
    theta τ (w+(m:ℂ)*τ)=0 := by
  induction m using Int.induction_on with
  | hz => simpa using hw
  | hp m hm =>
    push_cast at hm ⊢
    rw [show w+((m:ℂ)+1)*τ=w+(m:ℂ)*τ+τ by ring,theta_add_tau,hm,mul_zero]
  | hn m hm =>
    push_cast at hm ⊢
    have H:=theta_add_tau τ (w+(-(m:ℂ)-1)*τ)
    rw [show w+(-(m:ℂ)-1)*τ+τ=w+ -(m:ℂ)*τ by ring,hm] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (Complex.exp_ne_zero _)

lemma thetaP_zero_implies_theta_zero {τ w:ℂ} (hτ:0 < τ.im) (h:thetaP τ w=0):theta τ w=0 := by
  obtain ⟨m,n,rfl⟩:=thetaP_zero_to_lattice hτ h
  exact theta_zero_add_int_tau τ _ (theta_zero_add_int τ _ (theta_half_period_eq_zero τ) m) n

end
end R366
