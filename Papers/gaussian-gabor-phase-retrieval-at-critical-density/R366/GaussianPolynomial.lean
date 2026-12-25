import R366.BargmannActual
namespace R366
open Set Filter Complex Polynomial MeasureTheory
open scoped Classical Topology ENNReal ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 650000

def gaussianMonomial (n:ℕ):SignalL2:=(momentKernel_memLp n 0).toLp (momentKernel n 0)

lemma gaussianMonomial_ae (n:ℕ):gaussianMonomial n=ᵐ[volume] momentKernel n 0:=
    (momentKernel_memLp n 0).coeFn_toLp

lemma moment_inner_monomial (f:SignalL2)(n:ℕ):
    inner ℂ (gaussianMonomial n) f=gaussianMoment f n 0 := by
  rw [MeasureTheory.L2.inner_def,gaussianMoment]
  apply integral_congr_ae
  filter_upwards [gaussianMonomial_ae n] with t ht
  rw [ht,RCLike.inner_apply]
  simp [momentKernel,←Complex.exp_conj,map_pow,map_mul,map_neg,Complex.conj_ofReal,mul_comm]

lemma gaussianMoment_iterated (f:SignalL2)(n:ℕ):
    iteratedDeriv n (gaussianMoment f 0)=fun z=>(2*Real.pi:ℂ)^n*gaussianMoment f n z:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [iteratedDeriv_succ,ih]
    funext z
    have H:=((gaussianMoment_deriv f n z).const_mul ((2*Real.pi:ℂ)^n)).deriv
    rw [H,pow_succ]
    ring

lemma gaussianMoment_all_zero (f:SignalL2)(h:∀ n,gaussianMoment f n 0=0):
    ∀ z,gaussianMoment f 0 z=0:=by
  let p:=cauchyPowerSeries (gaussianMoment f 0) 0 1
  have hp:HasFPowerSeriesOnBall (gaussianMoment f 0) p 0 ∞:=
    (gaussianMoment_entire f 0).hasFPowerSeriesOnBall (R:=1) 0 (by norm_num)
  have hc:∀n,p n=0:=by
    intro n
    have hD:iteratedDeriv n (gaussianMoment f 0) 0=0:=by
      rw [gaussianMoment_iterated]
      simp [h]
    rw [iteratedDeriv_eq_iteratedFDeriv,hp.iteratedFDeriv_eq_sum_of_completeSpace] at hD
    have he:p n (fun _=>1)=0:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at hD
      exact (mul_eq_zero.mp hD).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    ext v
    rw [←ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p n),ContinuousMultilinearMap.mkPiRing_apply,he,smul_zero,ContinuousMultilinearMap.zero_apply]
  intro z
  have H:=hp.hasSum (y:=z) (by simp)
  rw [zero_add] at H
  simp_rw [hc,ContinuousMultilinearMap.zero_apply] at H
  exact H.unique hasSum_zero

/-- Dense span of genuine Gaussian monomials, using all actual Gaussian
moments and the critical integer-lattice injectivity, not a stipulated
Bargmann surjectivity theorem. -/
theorem gaussianMonomial_dense : Dense ((Submodule.span ℂ (range gaussianMonomial)):Set SignalL2) :=by
  let V:=Submodule.span ℂ (range gaussianMonomial)
  have hOrth:Vᗮ=⊥:=by
    apply le_antisymm ?_ bot_le
    intro f hf
    change f=0
    apply actualBargmann_zero_injective
    have hM:∀n,gaussianMoment f n 0=0:=by
      intro n
      rw [←moment_inner_monomial f n]
      exact Submodule.inner_right_of_mem_orthogonal ((show gaussianMonomial n∈V from Submodule.subset_span (Set.mem_range_self n))) hf
    intro z
    unfold actualBargmann
    rw [gaussianMoment_all_zero f hM,mul_zero]
  have hTop:V.topologicalClosure=⊤:=by
    rw [←Submodule.orthogonal_orthogonal_eq_closure,hOrth,Submodule.bot_orthogonal_eq_top]
  rw [dense_iff_closure_eq]
  change (V.topologicalClosure:Set SignalL2)=univ
  rw[hTop]
  rfl

lemma moment_monomial_shift (n:ℕ)(z:ℂ):gaussianMoment (gaussianMonomial n) 0 z=
    gaussianMoment (gaussianMonomial 0) n z:=by
  unfold gaussianMoment
  apply integral_congr_ae
  filter_upwards [gaussianMonomial_ae n,gaussianMonomial_ae 0] with t h1 h2
  rw [h1,h2]
  unfold momentKernel
  ring

lemma monomial_base_integral (z:ℂ):
    gaussianMoment (gaussianMonomial 0) 0 z=(1/2:ℂ)^(1/2:ℂ)*cexp (Real.pi*z^2/2):=by
  have hE: gaussianMoment (gaussianMonomial 0) 0 z=∫ t:ℝ,cexp (-(2*Real.pi:ℂ)*(t:ℂ)^2+(2*Real.pi*z)*t+0):=by
    unfold gaussianMoment
    apply integral_congr_ae
    filter_upwards [gaussianMonomial_ae 0] with t ht
    rw [ht]
    simp only [momentKernel,pow_zero,one_mul,mul_zero,add_zero,←Complex.exp_add]
    congr 1
    ring
  rw [hE,integral_cexp_quadratic (b:=-(2*Real.pi:ℂ)) (by norm_num [mul_re];positivity)]
  have h1:(Real.pi:ℂ)/(- -(2*Real.pi:ℂ))=(1/2:ℂ):=by field_simp [Real.pi_ne_zero];ring
  rw [h1]
  congr 2
  field_simp [Real.pi_ne_zero]
  ring

theorem monomial_moment_polynomial (n:ℕ):
    ∃ P:Polynomial ℂ,∀z,gaussianMoment (gaussianMonomial 0) n z=P.eval z*cexp (Real.pi*z^2/2) :=by
  induction n with
  | zero=>exact ⟨Polynomial.C ((1/2:ℂ)^(1/2:ℂ)),fun z=>by rw [Polynomial.eval_C,monomial_base_integral]⟩
  | succ n ih=>
    obtain ⟨P,hP⟩:=ih
    let Q:=Polynomial.C ((2*Real.pi:ℂ)⁻¹)*(P.derivative+Polynomial.C (Real.pi:ℂ)*Polynomial.X*P)
    refine ⟨Q,?_⟩
    intro z
    have H:=gaussianMoment_deriv (gaussianMonomial 0) n z
    have hEq:gaussianMoment (gaussianMonomial 0) n=fun w=>P.eval w*cexp (Real.pi*w^2/2):=funext hP
    rw [hEq] at H
    have hExp:HasDerivAt (fun w:ℂ=>Real.pi*w^2/2) (Real.pi*z) z:=by
      convert (((hasDerivAt_id z).pow 2).const_mul (Real.pi:ℂ)).div_const 2 using 1 <;> simp only [id_eq] <;> ring
    have HD:=P.hasDerivAt z |>.mul hExp.cexp
    have hDer:=H.unique HD
    unfold Q
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_X]
    have hconst:(2*Real.pi:ℂ)≠0:=mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    apply (mul_left_cancel₀ hconst)
    rw [hDer]
    field_simp [hconst]
    ring

theorem gaussianMonomial_Bargmann_polynomial (n:ℕ):
    ∃ P:Polynomial ℂ,∀z,actualBargmann (gaussianMonomial n) z=P.eval z:=by
  obtain ⟨P,hP⟩:=monomial_moment_polynomial n
  refine ⟨P,fun z=>?_⟩
  rw [actualBargmann,moment_monomial_shift,hP]
  rw [mul_comm (P.eval z),←mul_assoc,←Complex.exp_add,show -Real.pi*z^2/2+Real.pi*z^2/2=0 by ring,Complex.exp_zero,one_mul]

theorem span_Bargmann_polynomial {f:SignalL2}(hf:f∈Submodule.span ℂ (range gaussianMonomial)):
    ∃ P:Polynomial ℂ,∀z,actualBargmann f z=P.eval z:=by
  induction hf using Submodule.span_induction with
  | mem x hx=>obtain ⟨n,rfl⟩:=hx; exact gaussianMonomial_Bargmann_polynomial n
  | zero=>exact ⟨0,fun z=>by simp [bargmann_zero]⟩
  | add x y hx hy hP hQ=>
    obtain ⟨P,hP⟩:=hP
    obtain ⟨Q,hQ⟩:=hQ
    exact ⟨P+Q,fun z=>by rw [bargmann_add,hP,hQ,Polynomial.eval_add]⟩
  | smul c x hx hP=>
    obtain ⟨P,hP⟩:=hP
    exact ⟨Polynomial.C c*P,fun z=>by rw [bargmann_smul,hP,Polynomial.eval_mul,Polynomial.eval_C]⟩

end
end R366
