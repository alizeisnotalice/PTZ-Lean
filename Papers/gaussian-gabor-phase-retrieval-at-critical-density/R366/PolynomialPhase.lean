import R366.PolynomialGrowth
import R366.Defs
namespace R366
open Set Filter Complex Polynomial
open scoped Classical Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

lemma conj_eval_polynomial (P:Polynomial ℂ)(z:ℂ):
    (P.map (starRingEnd ℂ)).eval (conj z)=conj (P.eval z):=by
  induction P using Polynomial.induction_on' with
  | add p q hp hq=>simp[hp,hq]
  | monomial n a=>simp

def modulusPolynomial (P:Polynomial ℂ)(u v:ℂ):Polynomial ℂ :=
    P.comp (Polynomial.C u+Polynomial.C v*Polynomial.X)*
    (P.map (starRingEnd ℂ)).comp (Polynomial.C (conj u)+Polynomial.C (conj v)*Polynomial.X)

lemma modulusPolynomial_eval (P:Polynomial ℂ)(u v:ℂ)(t:ℝ):
    (modulusPolynomial P u v).eval (t:ℂ)=((‖P.eval (u+v*t)‖^2:ℝ):ℂ):=by
  unfold modulusPolynomial
  simp only [Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
  rw [show conj u+conj v*(t:ℂ)=conj (u+v*t) by simp,
      conj_eval_polynomial,Complex.mul_conj,Complex.sq_norm]

lemma modulusPolynomial_agrees_on_line {P Q:Polynomial ℂ}{u v:ℂ}
    (h:∀m:ℤ,‖P.eval (u+v*m)‖=‖Q.eval (u+v*m)‖):
    ∀t:ℝ,‖P.eval (u+v*t)‖=‖Q.eval (u+v*t)‖:=by
  have H:modulusPolynomial P u v=modulusPolynomial Q u v:=by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (show Function.Injective (fun m:ℤ=>(m:ℂ)) from Int.cast_injective)).mono
    rintro _ ⟨m,rfl⟩
    change (modulusPolynomial P u v).eval (m:ℂ)=(modulusPolynomial Q u v).eval (m:ℂ)
    rw [←Complex.ofReal_intCast,modulusPolynomial_eval,modulusPolynomial_eval]
    norm_cast <;> rw [h m]
  intro t
  have He:=congrArg (Polynomial.eval (t:ℂ)) H
  rw [modulusPolynomial_eval,modulusPolynomial_eval] at He
  have Hd:=Complex.ofReal_injective He
  nlinarith [norm_nonneg (P.eval (u+v*t)),norm_nonneg (Q.eval (u+v*t))]

theorem lattice_polynomial_moduli_global {τ:ℂ}(hτ:0<τ.im){P Q:Polynomial ℂ}
    (h:∀m n:ℤ,‖P.eval ((m:ℂ)+(n:ℂ)*τ)‖=‖Q.eval ((m:ℂ)+(n:ℂ)*τ)‖):
    ∀z,‖P.eval z‖=‖Q.eval z‖:=by
  have H:∀(n:ℤ)(t:ℝ),‖P.eval ((t:ℂ)+(n:ℂ)*τ)‖=‖Q.eval ((t:ℂ)+(n:ℂ)*τ)‖:=by
    intro n t
    have h1:∀m:ℤ,‖P.eval ((n:ℂ)*τ+1*m)‖=‖Q.eval ((n:ℂ)*τ+1*m)‖:=by
      intro m
      simpa [add_comm] using h m n
    simpa [add_comm] using modulusPolynomial_agrees_on_line h1 t
  have H':∀x y:ℝ,‖P.eval ((x:ℂ)+(y:ℂ)*τ)‖=‖Q.eval ((x:ℂ)+(y:ℂ)*τ)‖:=by
    intro x y
    have h1:∀n:ℤ,‖P.eval ((x:ℂ)+τ*n)‖=‖Q.eval ((x:ℂ)+τ*n)‖:=by
      intro n;simpa [mul_comm] using H n x
    simpa [mul_comm] using modulusPolynomial_agrees_on_line h1 y
  intro z
  let y:=z.im/τ.im
  let x:=z.re-y*τ.re
  have he:z=(x:ℂ)+(y:ℂ)*τ:=by
    apply Complex.ext
    · dsimp[x,y];simp [add_re,mul_re]
    · dsimp[x,y];simp [add_im,mul_im];field_simp [ne_of_gt hτ]
  rw [he]
  exact H' x y

/-- Two entire functions with everywhere equal magnitude differ by one
global phase; the proof uses a local maximum of the genuine holomorphic
quotient and the analytic identity principle. -/
theorem entire_global_phase {F G:ℂ→ℂ}(hF:Differentiable ℂ F)(hG:Differentiable ℂ G)
    (h:∀z,‖F z‖=‖G z‖):∃ω:ℂ,‖ω‖=1 ∧ ∀z,G z=ω*F z:=by
  by_cases h0:∀z,F z=0
  · refine ⟨1,by simp,fun z=>?_⟩
    have H:=h z
    rw [h0 z,norm_zero] at H
    simp [h0 z,norm_eq_zero.mp H.symm]
  push_neg at h0
  obtain ⟨z,hz⟩:=h0
  let R(w:ℂ):ℂ:=G w/F w
  have hNear:∀ᶠ w in 𝓝 z,F w≠0:=(hF.continuous.continuousAt).eventually_ne hz
  have hRnorm:∀ᶠ w in 𝓝 z,‖R w‖=1:=by
    filter_upwards [hNear] with w hw
    change ‖G w/F w‖=1
    rw [norm_div,←h w,div_self (norm_ne_zero_iff.mpr hw)]
  have hRz:‖R z‖=1:=hRnorm.self_of_nhds
  have hd:∀ᶠ w in 𝓝 z,DifferentiableAt ℂ R w:=by
    filter_upwards [hNear] with w hw
    exact (hG w).div (hF w) hw
  have hMax:IsLocalMax (norm ∘ R) z:=by
    change ∀ᶠ w in 𝓝 z,‖R w‖≤‖R z‖
    filter_upwards [hRnorm] with w hw
    rw [hw,hRz]
  have hEq:=Complex.eventually_eq_of_isLocalMax_norm hd hMax
  let ω:=R z
  refine ⟨ω,hRz,?_⟩
  have hNearEq:G=ᶠ[𝓝 z] fun w=>ω*F w:=by
    filter_upwards [hEq,hNear] with w h1 h2
    exact (div_eq_iff h2).mp h1
  have hA:AnalyticOnNhd ℂ (fun w=>ω*F w) univ:=fun w _=> ((differentiable_const ω).mul hF).analyticAt w
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun w _=>hG.analyticAt w) hA hNearEq)

/-- Every polynomial entire function has unique phase retrieval among
all entire functions of the smaller Gaussian growth class, not merely
among other polynomials. -/
theorem polynomial_entire_lattice_unique {τ:ℂ}(hτ:0<τ.im){A:ℝ}(hA:0≤A)(hAB:A<latticeWeight τ)
    (P:Polynomial ℂ){F:ℂ→ℂ}(hF:Differentiable ℂ F)(hGrowth:finiteGrowth A F)
    (h:∀m n:ℤ,‖P.eval ((m:ℂ)+(n:ℂ)*τ)‖=‖F ((m:ℂ)+(n:ℂ)*τ)‖):
    ∃ω:ℂ,‖ω‖=1 ∧ ∀z,F z=ω*P.eval z:=by
  let B:ℝ:=(A+latticeWeight τ)/2
  have h1:A<B:=by dsimp[B];linarith
  have h2:B<latticeWeight τ:=by dsimp[B];linarith
  obtain ⟨C,hC,hP⟩:=polynomial_growth_bound P
  have hSample:∀m n:ℤ,‖F ((m:ℂ)+(n:ℂ)*τ)‖≤C*(1+‖(m:ℂ)+(n:ℂ)*τ‖)^P.natDegree:=by
    intro m n;rw [←h m n];exact hP _
  obtain ⟨D,hD,hDgrowth⟩:=lattice_samples_polynomial_growth hτ hA h1 h2 hF hGrowth hC P.natDegree hSample
  obtain ⟨Q,hQ⟩:=entire_polynomial_of_growth hF hD P.natDegree hDgrowth
  have H:∀m n:ℤ,‖P.eval ((m:ℂ)+(n:ℂ)*τ)‖=‖Q.eval ((m:ℂ)+(n:ℂ)*τ)‖:=by intro m n;rw[←hQ];exact h m n
  have hw:∀z,‖P.eval z‖=‖F z‖:=by intro z;rw[hQ];exact lattice_polynomial_moduli_global hτ H _
  exact entire_global_phase P.differentiable hF hw

end
end R366
