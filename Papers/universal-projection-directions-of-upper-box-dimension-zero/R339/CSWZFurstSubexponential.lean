import R339.CSWZFurstStickyPath
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Explicit dyadic subexponential budget. Closure under the
finite polynomial operations in the multiscale proof is proved
from actual real exponential asymptotics. -/
def SubexpBudget (f:ℕ→ℝ):Prop:=(∀j,0≤f j)∧∀a:ℝ,0<a→∀ᶠ j:ℕ in atTop,f j≤(dyScale j)^(-a)

lemma subexpBudget_const {c:ℝ}(hc:0≤c):SubexpBudget (fun _=>c):=by
  refine ⟨fun _=>hc,?_⟩
  intro a ha
  have H:=((dyScale_pos_power_zero ha).const_mul c).eventually (gt_mem_nhds (by simp:c*0<(1:ℝ)))
  filter_upwards [H] with j hj
  rw [Real.rpow_neg (dyScale_pos j).le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos (dyScale_pos j) a)]
  exact hj.le

lemma subexpBudget_natCast:SubexpBudget (fun j=>(j:ℝ)):=by
  refine ⟨fun j=>Nat.cast_nonneg _,?_⟩
  intro a ha
  have H:=dyScale_quadratic_decay ha
  have hE:=H.eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  filter_upwards [hE] with j hj
  rw [Real.rpow_neg (dyScale_pos j).le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos (dyScale_pos j) a)]
  refine le_of_lt ((mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) j]) (Real.rpow_nonneg (dyScale_pos j).le a)).trans_lt hj)

lemma subexpBudget_add {f g:ℕ→ℝ}(hf:SubexpBudget f)(hg:SubexpBudget g):SubexpBudget (fun j=>f j+g j):=by
  refine ⟨fun j=>add_nonneg (hf.1 j) (hg.1 j),?_⟩
  intro a ha
  filter_upwards [hf.2 (a/2) (by linarith),hg.2 (a/2) (by linarith),(subexpBudget_const (show 0≤(2:ℝ) by norm_num)).2 (a/2) (by linarith)] with j h1 h2 h3
  calc
    _≤2*(dyScale j)^(-(a/2)):=by linarith only [h1,h2]
    _≤(dyScale j)^(-(a/2))*(dyScale j)^(-(a/2)):=mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (dyScale_pos j).le _)
    _=_:=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring

lemma subexpBudget_mul {f g:ℕ→ℝ}(hf:SubexpBudget f)(hg:SubexpBudget g):SubexpBudget (fun j=>f j*g j):=by
  refine ⟨fun j=>mul_nonneg (hf.1 j) (hg.1 j),?_⟩
  intro a ha
  filter_upwards [hf.2 (a/2) (by linarith),hg.2 (a/2) (by linarith)] with j h1 h2
  exact (mul_le_mul h1 h2 (hg.1 j) (Real.rpow_nonneg (dyScale_pos j).le _)).trans_eq (by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring)

lemma subexpBudget_rpow {f:ℕ→ℝ}(hf:SubexpBudget f){s:ℝ}(hs:0≤s):SubexpBudget (fun j=>(f j)^s):=by
  refine ⟨fun j=>Real.rpow_nonneg (hf.1 j) _,?_⟩
  intro a ha
  let c:=a/(s+1)
  have hc:0<c:=div_pos ha (by linarith)
  have H:c*s≤a:=by
    have H1:c*(s+1)=a:=(div_mul_cancel₀ _ (by linarith))
    linarith only [H1,hc]
  filter_upwards [hf.2 c hc] with j hj
  exact (Real.rpow_le_rpow (hf.1 j) hj hs).trans (by rw [←Real.rpow_mul (dyScale_pos j).le];exact Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith))

lemma subexpBudget_pow {f:ℕ→ℝ}(hf:SubexpBudget f)(s:ℕ):SubexpBudget (fun j=>(f j)^s):=by
  simpa only [Real.rpow_natCast] using subexpBudget_rpow hf (Nat.cast_nonneg (α:=ℝ) s)

lemma regularStepLoss_subexp (k m:ℕ)(t:ℝ):
    SubexpBudget (fun j=>regularStepLoss (k+m) ((j+2)*(k+m+k*m)) t):=by
  unfold regularStepLoss furstQloss furstLocalLoss furstLoss
  push_cast
  repeat' first | apply subexpBudget_add | apply subexpBudget_mul | apply subexpBudget_pow
  all_goals first | exact subexpBudget_natCast | apply subexpBudget_const; positivity

lemma stickyPathLoss_subexp (k m:ℕ)(κ:ℝ)(hκ:0≤κ):
    SubexpBudget (fun j=>stickyPathLoss k m ((j+2)*(k+m+k*m)) κ):=by
  unfold stickyPathLoss stickyDirectionLoss furstProductLoss furstLoss
  push_cast
  repeat' first | apply subexpBudget_add | apply subexpBudget_mul | apply subexpBudget_pow | apply subexpBudget_rpow _ hκ
  all_goals first | exact subexpBudget_natCast | apply subexpBudget_const; positivity

end
end R339.CSWZ
