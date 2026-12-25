import Gilbert.FeasibleLadders
noncomputable section
open Filter
open scoped Topology
namespace GS.Multiscale
/-- Turn the three independent caps (ambient dimension, mass diversity and
mass ratio) into an integer number of actual dyadic scales. -/
theorem choose_levels {t:ℝ}(tp:0<t)(t1:t≤1){q:ℕ}(hq:4≤q)(H:Option ℕ)(R:Option ℝ)
    (H1:∀ h∈H,1≤h)(R1:∀ r∈R,1≤r):
    ∃ j:ℕ,(2:ℝ)^j≤(q:ℝ)^t ∧ (∀ h∈H,j+1≤h) ∧ (∀ r∈R,(2:ℝ)^j≤r) ∧
      (t/8)*massFactor (q+1) H R≤j+1 := by
  let M:=massFactor (q+1) H R
  have q4:(4:ℝ)≤q:=by exact_mod_cast hq
  have qp:(0:ℝ)<q:=by linarith
  have log2p:0<Real.log 2:=Real.log_pos (by norm_num)
  have log2l:Real.log 2≤1:=by linarith only [Real.log_two_lt_d9]
  have logq:1≤Real.log q:=by
    have c:=Real.log_le_log (by norm_num:0<(4:ℝ)) q4
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at c
    linarith only [c,Real.log_two_gt_d9]
  have logD:1≤Real.log ((q+1:ℕ):ℝ):=by apply logq.trans (Real.log_le_log qp _);push_cast;linarith
  have M1:1≤M:=by
    unfold M massFactor;apply le_min logD;apply le_min
    · cases H with
      | none=>exact logD
      | some h=>change (1:ℝ)≤h;exact_mod_cast H1 h rfl
    · cases R with
      | none=>exact logD
      | some r=>simpa using add_le_add_left (Real.log_nonneg (R1 r rfl)) 1
  have MD:M≤Real.log ((q+1:ℕ):ℝ):=min_le_left _ _
  have Dq:Real.log ((q+1:ℕ):ℝ)≤2*Real.log q:=by
    rw [two_mul,←Real.log_mul qp.ne' qp.ne'];apply Real.log_le_log (by positivity)
    push_cast;nlinarith only [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) (show 0≤(q:ℝ) by positivity),q4]
  let y:=t/4*(M-1);let j:=⌊y⌋₊
  have y0:0≤y:=mul_nonneg (by positivity) (sub_nonneg.mpr M1)
  have J:(j:ℝ)≤y:=Nat.floor_le y0
  have Y:y<(j:ℝ)+1:=Nat.lt_floor_add_one y
  have yM:y≤M-1:=by apply (mul_le_mul_of_nonneg_right (show t/4≤1 by linarith) (sub_nonneg.mpr M1)).trans_eq;ring
  have logJ:(j:ℝ)*Real.log 2≤y:=(mul_le_mul_of_nonneg_left log2l (Nat.cast_nonneg j)).trans (by simpa using J)
  have pj:Real.log ((2:ℝ)^j)=(j:ℝ)*Real.log 2:=Real.log_pow _ _
  refine ⟨j,?_,?_,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos qp t)).mp
    rw [pj,Real.log_rpow qp];apply logJ.trans
    have m: M-1≤4*Real.log q:=by linarith only [logq,MD,Dq]
    have b:=mul_le_mul_of_nonneg_left m (show 0≤t/4 by positivity)
    change t/4*(M-1)≤_;linarith only [b]
  · intro h hh
    cases H with
    | none=>contradiction
    | some g=>
      have eq:g=h:=Option.some.inj hh
      subst h
      have m:M≤(g:ℝ):=(min_le_right _ _).trans (min_le_left _ _)
      exact_mod_cast (show (j:ℝ)+1≤g by linarith only [J,yM,m])
  · intro r hr
    cases R with
    | none=>contradiction
    | some s=>
      have eq:s=r:=Option.some.inj hr
      subst r
      have m:M≤1+Real.log s:=(min_le_right _ _).trans (min_le_right _ _)
      apply (Real.log_le_log_iff (by positivity) (lt_of_lt_of_le (by norm_num:0<(1:ℝ)) (R1 s rfl))).mp
      rw [pj];linarith only [logJ,yM,m]
  · change t/8*M≤(j:ℝ)+1
    dsimp only [y] at Y
    have j0:0≤(j:ℝ):=Nat.cast_nonneg _
    linarith only [Y,j0,t1]
end GS.Multiscale
