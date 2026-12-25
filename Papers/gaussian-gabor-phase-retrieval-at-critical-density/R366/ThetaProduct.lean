import R366.ThetaAndZak
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.NormedSpace.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
namespace R366
open Set Filter Complex
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

lemma theta_eq_jacobi (τ w:ℂ):theta τ w=jacobiTheta₂ w τ := by
  unfold theta jacobiTheta₂
  apply tsum_congr
  intro k
  unfold thetaTerm jacobiTheta₂_term
  congr 1;ring

lemma theta_summable (τ w:ℂ) (hτ:0 < τ.im):Summable (thetaTerm τ w) := by
  apply (summable_jacobiTheta₂_term_iff w τ).mpr hτ |>.congr
  intro k
  unfold thetaTerm jacobiTheta₂_term
  congr 1;ring

lemma theta_entire (τ:ℂ) (hτ:0 < τ.im):Differentiable ℂ (theta τ) := by
  intro w
  have h:=differentiableAt_jacobiTheta₂_fst w hτ
  convert h using 1
  funext z
  exact theta_eq_jacobi τ z

def thetaQ (τ:ℂ):ℂ:=Complex.exp (Real.pi*Complex.I*τ)

lemma thetaQ_ne_zero (τ:ℂ):thetaQ τ≠0:=Complex.exp_ne_zero _
lemma thetaQ_norm_lt {τ:ℂ} (hτ:0 < τ.im):‖thetaQ τ‖<1 := by
  rw [thetaQ,Complex.norm_exp]
  apply Real.exp_lt_one_iff.mpr
  simp [Complex.mul_re,Complex.mul_im]
  exact mul_pos Real.pi_pos hτ

/-- Elementary theta product factors; excluded factors are set to one
to permit a local zero factorization without changing other terms. -/
def thetaCoeff (q:ℂ) (exc:Option ℕ) (n:ℕ):ℂ :=
  if exc=some n then 0 else q*(q^2)^n

def thetaAux (q:ℂ) (exc:Option ℕ) (z:ℂ):ℂ :=
  ∏' n:ℕ, (1+thetaCoeff q exc n*z)

lemma thetaCoeff_norm (q:ℂ) (exc:Option ℕ) (n:ℕ) :
    ‖thetaCoeff q exc n‖ ≤ ‖q‖*(‖q‖^2)^n := by
  unfold thetaCoeff
  split_ifs
  · simp;positivity
  · rw [norm_mul,norm_pow,norm_pow]

lemma thetaAux_summable (q:ℂ) (hq:‖q‖ < 1) (exc:Option ℕ) (z:ℂ) :
    Summable (fun n:ℕ=>thetaCoeff q exc n*z) := by
  have H : ‖(‖q‖^2:ℝ)‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)];nlinarith [norm_nonneg q]
  have hS:=((summable_geometric_of_norm_lt_one H).mul_left ‖q‖).mul_right ‖z‖
  exact hS.of_norm_bounded _ (fun n=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (thetaCoeff_norm q exc n) (norm_nonneg _))

lemma thetaAux_multipliable (q:ℂ) (hq:‖q‖ < 1) (exc:Option ℕ) (z:ℂ) :
    Multipliable (fun n:ℕ=>1+thetaCoeff q exc n*z) :=
  Complex.multipliable_one_add_of_summable (thetaAux_summable q hq exc z)

lemma thetaAux_ne_zero (q:ℂ) (hq:‖q‖ < 1) (exc:Option ℕ) (z:ℂ)
    (hn:∀ n:ℕ,1+thetaCoeff q exc n*z≠0) : thetaAux q exc z≠0 := by
  unfold thetaAux
  rw [←Complex.cexp_tsum_eq_tprod hn (Complex.summable_log_one_add_of_summable (thetaAux_summable q hq exc z))]
  exact Complex.exp_ne_zero _

theorem thetaAux_entire (q:ℂ) (hq:‖q‖ < 1) (exc:Option ℕ) :
    Differentiable ℂ (thetaAux q exc) := by
  have hProd : HasProdLocallyUniformlyOn (fun n z=>1+thetaCoeff q exc n*z) (thetaAux q exc) univ := by
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K hK hCompact
    obtain ⟨R,hR⟩:=isBounded_iff_forall_norm_le.mp hCompact.isBounded
    let C:=max 0 R
    have hGeom : ‖(‖q‖^2:ℝ)‖<1 := by rw [Real.norm_of_nonneg (by positivity)];nlinarith [norm_nonneg q]
    have hSum := ((summable_geometric_of_norm_lt_one hGeom).mul_left ‖q‖).mul_right C
    apply Summable.hasProdUniformlyOn_nat_one_add hCompact hSum
    · exact Filter.Eventually.of_forall (fun n z hz=>by
        rw [norm_mul]
        exact mul_le_mul (thetaCoeff_norm q exc n) ((hR z hz).trans (le_max_right _ _)) (norm_nonneg _) (by positivity))
    · intro n;fun_prop
  have hDiff:= (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hProd).differentiableOn
      (Filter.Eventually.of_forall (fun n=>by fun_prop)) isOpen_univ
  exact differentiableOn_univ.mp hDiff

def thetaF (q z:ℂ):ℂ:=thetaAux q none z

lemma thetaF_entire (q:ℂ) (hq:‖q‖ < 1):Differentiable ℂ (thetaF q) :=
  thetaAux_entire q hq none

lemma thetaF_shift (q z:ℂ) (hq:‖q‖ < 1):
    thetaF q z=(1+q*z)*thetaF q (q^2*z) := by
  unfold thetaF thetaAux
  simp only [thetaCoeff,reduceCtorEq,if_false]
  have H:Multipliable (fun n:ℕ=>1+q*(q^2)^(n+1)*z):=by
    convert thetaAux_multipliable q hq none (q^2*z) using 1
    funext n
    simp only [thetaCoeff,reduceCtorEq,if_false,pow_succ]
    ring
  rw [tprod_eq_zero_mul' H]
  simp only [pow_zero,mul_one]
  congr 1
  apply tprod_congr
  intro n
  rw [pow_succ]
  ring

lemma thetaF_factor (q z:ℂ) (hq:‖q‖ < 1) (n:ℕ):
    thetaF q z=(1+q*(q^2)^n*z)*thetaAux q (some n) z := by
  unfold thetaF thetaAux
  let f(m:ℕ):ℂ:=1+q*(q^2)^m*z
  have hE:(Function.update f n 1)=(fun m=>1+thetaCoeff q (some n) m*z) := by
    funext m
    by_cases hm:m=n
    · subst m;simp [Function.update,thetaCoeff]
    · simp [Function.update,thetaCoeff,hm,Ne.symm hm,f]
  have hM:Multipliable (Function.update f n 1):=by rw [hE];exact thetaAux_multipliable q hq (some n) z
  have H:=Multipliable.tprod_eq_mul_tprod_ite' n hM
  simp only [thetaCoeff,reduceCtorEq,if_false]
  change (∏' m,f m)=_
  rw [H]
  congr 1
  apply tprod_congr
  intro m
  by_cases hm:m=n
  · subst m;simp [thetaCoeff]
  · simp [thetaCoeff,hm,Ne.symm hm,f]

lemma thetaF_zero_iff (q z:ℂ) (hq:‖q‖ < 1):
    thetaF q z=0 ↔ ∃ n:ℕ,1+q*(q^2)^n*z=0 := by
  constructor
  · intro h
    by_contra! H
    exact thetaAux_ne_zero q hq none z (fun n=>by simpa [thetaCoeff] using H n) h
  · rintro ⟨n,hn⟩
    rw [thetaF_factor q z hq n,hn,zero_mul]

lemma thetaCoeff_distinct {q:ℂ} (hq:‖q‖ < 1) (hq0:q≠0) {m n:ℕ} (h:m≠n) :
    q*(q^2)^m≠q*(q^2)^n := by
  intro he
  have H:=congrArg norm he
  simp only [norm_mul,norm_pow] at H
  have hQ:0 < ‖q‖:=norm_pos_iff.mpr hq0
  have hEq:(‖q‖^2)^m=(‖q‖^2)^n:=mul_left_cancel₀ hQ.ne' H
  exact h (StrictAnti.injective (pow_right_strictAnti₀ (by positivity : 0 < ‖q‖^2) (by nlinarith : ‖q‖^2<1)) hEq)

lemma thetaAux_omit_ne_zero {q z:ℂ} (hq:‖q‖ < 1) (hq0:q≠0) {n:ℕ}
    (hz:1+q*(q^2)^n*z=0) : thetaAux q (some n) z≠0 := by
  apply thetaAux_ne_zero q hq
  intro m
  by_cases hm:m=n
  · subst m;simp [thetaCoeff]
  · simp only [thetaCoeff,Option.some.injEq,Ne.symm hm,if_false]
    intro H
    have hz0:z≠0:=by intro e;rw [e,mul_zero,add_zero] at hz;norm_num at hz
    have HE:q*(q^2)^m*z=q*(q^2)^n*z:=by linear_combination H-hz
    exact thetaCoeff_distinct hq hq0 hm (mul_right_cancel₀ hz0 HE)

end
end R366
