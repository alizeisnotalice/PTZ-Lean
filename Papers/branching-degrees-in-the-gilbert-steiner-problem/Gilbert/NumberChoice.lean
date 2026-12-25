import Gilbert.LadderStar
noncomputable section
open Filter Set
open scoped Topology
namespace GS.Multiscale
/-- Fixed-p constants are all dimension-independent. The exponent t allows
up to t log₂ q mass scales; it is chosen strictly below both error budgets. -/
theorem core_parameters {p:ℝ}(hp:1/2<p)(p1:p<1):
    ∃ β δ η s₀ b t:ℝ, 0<β ∧ β≤1 ∧ 0<δ ∧ δ≤1 ∧ 0<η ∧ η≤δ ∧ 0<s₀ ∧ 0<b ∧ 0<t ∧ t≤1 ∧
    t*(1-p)<1/4 ∧ t*p<(1/(2*(1-p)))*(2*p-1) ∧
    max (((2:ℝ)^(p-1))^2) (β^(2*p-1))+9*δ≤1 ∧
    ((1-β)/β)^(2*p-1)≤p/2 ∧
    4*η^2≤p*GS.Levels.δ p/(2*(1+GS.Levels.δ p)) ∧
    ∀ {x K q:ℝ},0<x → 0<K → 0<q → K≤b*q^(1/(2*(1-p))) → ∀ n, Receiver p x K q 4 η s₀ n := by
  let h:=1/(2*(1-p)); let f:=2*p-1
  have pp:0<p:=by linarith
  have ap:0<1-p:=sub_pos.mpr p1
  have fp:0<f:=by dsimp only [f];linarith
  have h0:0<h:=by dsimp only [h];positivity
  let c:=(p/2)^(1/f);let β:=1/(1+c)
  have cp:0<c:=Real.rpow_pos_of_pos (by linarith) _
  have βp:0<β:=by dsimp only [β];positivity
  have β1:β<1:=by dsimp only [β];rw [div_lt_one (by positivity)];linarith
  have cP:c^f=p/2 := by dsimp only [c];rw [←Real.rpow_mul (by linarith),one_div_mul_cancel fp.ne',Real.rpow_one]
  have ratio:(1-β)/β=c:=by dsimp only [β];field_simp <;> ring
  let A:=(2:ℝ)^(p-1)
  have Ap:0<A:=Real.rpow_pos_of_pos (by norm_num) _
  have A1:A<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let m:=max (A^2) (β^f)
  have m0:0≤ m := (sq_nonneg A).trans (le_max_left _ _)
  have m1:m<1:=max_lt (by nlinarith only [mul_pos (sub_pos.mpr A1) (show 0<1+A by linarith)]) (Real.rpow_lt_one βp.le β1 fp)
  let δ:=(1-m)/10
  have δp:0<δ:=by dsimp only [δ];linarith
  have δ1:δ≤1:=by dsimp only [δ];linarith
  have Δp:0<GS.Levels.δ p:=by unfold GS.Levels.δ;positivity
  let κ:=p*GS.Levels.δ p/(2*(1+GS.Levels.δ p))
  have κp:0<κ:=by dsimp only [κ];positivity
  let η:=min δ (Real.sqrt κ/2)
  have ηp:0<η:=lt_min δp (div_pos (Real.sqrt_pos.mpr κp) (by norm_num))
  have es:=mul_self_le_mul_self ηp.le (min_le_right δ (Real.sqrt κ/2))
  have Y:4*η^2≤κ:=by nlinarith only [es,Real.sq_sqrt κp.le]
  obtain ⟨s₀,b,sp,bp,r⟩:=GS.Levels.uniform_transverse hp p1 (by norm_num : 0<(4:ℝ)) ηp
  let t:=min (1/8:ℝ) (h*f/(2*p))
  have tp:0<t:=lt_min (by norm_num) (by positivity)
  have t1:t≤1/8:=min_le_left _ _
  have ta:=mul_le_mul_of_nonneg_right t1 ap.le
  have tc:=mul_le_mul_of_nonneg_right (min_le_right (1/8:ℝ) (h*f/(2*p))) pp.le
  have exactC:h*f/(2*p)*p=h*f/2:=by field_simp <;> ring
  rw [exactC] at tc
  refine ⟨β,δ,η,s₀,b,t,βp,β1.le,δp,δ1,ηp,min_le_left _ _,sp,bp,tp,by linarith,by linarith,by
    change t*p≤h*f/2 at tc; change t*p<h*f;exact tc.trans_lt (half_lt_self (mul_pos h0 fp)),?_,?_,Y,?_⟩
  · change m+9*δ≤1;dsimp only [δ];linarith
  · rw [ratio];exact cP.le
  · intro x K q xp kp qp kb n Y yp; exact r xp yp kp qp kb n
end GS.Multiscale
