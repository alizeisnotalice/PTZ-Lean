import R339.CSWZFurstSubexponential
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact reciprocal protection parameter in the finite simultaneous
fiber regularization theorem. The incidence count may vary arbitrarily
with scale, subject only to the actual finite polynomial-exponential
cardinality bound of the geometric grid. -/
def protectedTreeLoss (R N:ℕ):ℝ:=2*(R:ℝ)*((Nat.log 2 N+1:ℕ):ℝ)^R

lemma protectedTreeLoss_nonneg (R N:ℕ):0≤protectedTreeLoss R N:=by unfold protectedTreeLoss;positivity

theorem protectedTreeLoss_subpower (D R:ℕ){a:ℝ}(ha:0<a):
    ∀ᶠ j:ℕ in atTop,∀N:ℕ,N≤2^((j+2)*D)→protectedTreeLoss R N≤dyScale j^(-a):=by
  have hPoly:SubexpBudget (fun j=>2*(R:ℝ)*(((j:ℝ)+2)*(D:ℝ)+1)^R):=by
    repeat' first | apply subexpBudget_mul | apply subexpBudget_add | apply subexpBudget_pow
    all_goals first | exact subexpBudget_natCast | apply subexpBudget_const;positivity
  filter_upwards [hPoly.2 a ha] with j hj
  intro N hN
  have hLog:Nat.log 2 N ≤ (j+2)*D:=by
    have H:=Nat.log_mono_right (b:=2) hN
    rwa [Nat.log_pow (by norm_num)] at H
  refine (show protectedTreeLoss R N ≤ 2*(R:ℝ)*(((j:ℝ)+2)*(D:ℝ)+1)^R from ?_).trans hj
  unfold protectedTreeLoss
  have H:((Nat.log 2 N+1:ℕ):ℝ)≤((j:ℝ)+2)*(D:ℝ)+1:=by exact_mod_cast Nat.succ_le_succ hLog
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H _) (by positivity)

lemma dyScale_rpow_eq_two (j:ℕ)(a:ℝ):dyScale j^(-a)=(2:ℝ)^(a*(j:ℝ)):=by
  rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0<(2:ℝ))]
  congr 1
  ring

/-- Actual error in descendant logarithms is sublinear uniformly for
the genuine finite tree refinement with a fixed number of maps. -/
theorem protectedTreeLog_sublinear (D R:ℕ)(hR:0<R){a:ℝ}(ha:0<a):
    ∀ᶠ j:ℕ in atTop,∀N:ℕ,N≤2^((j+2)*D)→
      2*protectedTreeLoss R N≤dyScale j^(-a)∧
      2*Real.log (2*protectedTreeLoss R N)/Real.log 2≤(2*a)*(j:ℝ):=by
  filter_upwards [protectedTreeLoss_subpower D R (a:=a/2) (by positivity),
    (subexpBudget_const (show 0≤(2:ℝ) by norm_num)).2 (a/2) (by positivity)] with j hL h2
  intro N hN
  have hB:2*protectedTreeLoss R N≤dyScale j^(-a):=by
    calc
      _≤dyScale j^(-(a/2))*dyScale j^(-(a/2)):=mul_le_mul h2 (hL N hN) (protectedTreeLoss_nonneg _ _) (Real.rpow_nonneg (dyScale_pos j).le _)
      _=_:=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring
  have h2L:0<2*protectedTreeLoss R N:=by unfold protectedTreeLoss;positivity
  have H:=Real.log_le_log h2L hB
  rw [dyScale_rpow_eq_two,Real.log_rpow (by norm_num:0<(2:ℝ))] at H
  refine ⟨hB,(div_le_iff₀ (Real.log_pos (by norm_num))).mpr ?_⟩
  nlinarith only [H]
end
end R339.CSWZ
