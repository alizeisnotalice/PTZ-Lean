import Mathlib
namespace R339.CSWZ
open Set Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_iterated_derivative (f:E→ℝ) (hf:ContDiff ℝ 3 f) (x y:E) (t:ℝ) {n:ℕ} (hn:n≤3):
    iteratedDeriv n (fun t:ℝ=>f (x+t•y)) t=
      iteratedFDeriv ℝ n f (x+t•y) (fun _=>y):=by
  let L:ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hf':ContDiff ℝ 3 (fun z:E=>f (x+z)):=hf.comp (contDiff_const.add contDiff_id)
  have h:=L.iteratedFDeriv_comp_right hf' t (i:=n) (by exact_mod_cast hn)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n ((fun z:E=>f (x+z)) ∘ L) t (fun _=>1)=_
  rw [h,ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_comp_add_left]
  simp [L]

lemma line_derivative_within (f:E→ℝ) (hf:ContDiff ℝ 3 f) (x y:E) (t:ℝ) {n:ℕ} (hn:n≤3)
    (ht:t∈Icc (0:ℝ) 1):
    iteratedDerivWithin n (fun t:ℝ=>f (x+t•y)) (Icc 0 1) t=
      iteratedFDeriv ℝ n f (x+t•y) (fun _=>y):=by
  let g:=fun t:ℝ=>f (x+t•y)
  have hg:ContDiff ℝ n g:=(hf.of_le (by exact_mod_cast hn)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  change iteratedDerivWithin n g _ t=_
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one) hg.contDiffAt ht,←iteratedDeriv_eq_iteratedFDeriv]
  exact line_iterated_derivative f hf x y t hn

/-- Multivariate, second-order Taylor expansion derived directly
from the real one-dimensional Taylor remainder on each line. -/
theorem lindeberg_taylor (f:E→ℝ) (hf:ContDiff ℝ 3 f) {M:ℝ}
    (hM:∀x,‖iteratedFDeriv ℝ 3 f x‖≤M) (x y:E):
    |f (x+y)-f x-(fderiv ℝ f x) y-
       (iteratedFDeriv ℝ 2 f x (fun _=>y))/2|≤M*‖y‖^3/2:=by
  let g:=fun t:ℝ=>f (x+t•y)
  have hg:ContDiff ℝ 3 g:=hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hC:∀t∈Icc (0:ℝ) 1,‖iteratedDerivWithin 3 g (Icc 0 1) t‖≤M*‖y‖^3:=by
    intro t ht
    rw [line_derivative_within f hf x y t (by norm_num) ht]
    calc
      _≤‖iteratedFDeriv ℝ 3 f (x+t•y)‖*∏_i:Fin 3,‖y‖:=(iteratedFDeriv ℝ 3 f (x+t•y)).le_opNorm _
      _≤_:=by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin];exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have H:=taylor_mean_remainder_bound (f:=g) (n:=2) (a:=0) (b:=1) (x:=1)
    zero_le_one hg.contDiffOn (by simp) hC
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval] at H
  rw [line_derivative_within f hf x y 0 (by norm_num) (by simp),line_derivative_within f hf x y 0 (by norm_num) (by simp)] at H
  norm_num [g,Real.norm_eq_abs,Nat.factorial,iteratedFDeriv_one_apply,smul_eq_mul] at H
  simp only [Nat.zero_add,Nat.reduceAdd,iteratedFDeriv_one_apply] at H
  convert H using 1
  congr 1
  ring

end
end R339.CSWZ
