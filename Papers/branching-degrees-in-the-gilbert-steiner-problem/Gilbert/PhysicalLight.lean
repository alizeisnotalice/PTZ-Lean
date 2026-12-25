import Gilbert.LightNormalize
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
theorem physical_light {k q n:ℕ} {p x s₀ μ δ η β:ℝ} (hp:1/2<p) (p1:p<1) (k0:0<k) (xp:0<x)
    (sp:0<s₀) (μ0:0≤μ) (β0:0≤β)(β1:β≤1)(δ0:0≤δ)(δ1:δ≤1)(ηδ:η≤δ)
    (E:ℝ→Fin k→Space q) (unit:∀ r∈ladder n x,∀ i,‖E r i‖=1)
    (I:Finset (ℝ×(Fin k×Bool))) (ne:I.Nonempty) (inside:∀ i∈I,i.1∈ladder n x)
    (light:∀ r∈ladder n x,occupancy I r≤1/2) (nondominant:∀ i∈I,i.1≤β*(∑ j∈I,j.1))
    (coh:∀ i∈I,∀ j∈I,i≠j → ⟪anti (E i.1) i.2,anti (E j.1) j.2⟫≤μ)
    (recv:Receiver p x (2*k) q 4 η s₀ n)
    (wbound:∀ r∈ladder n x,rowNorm E I r≤4*(Real.sqrt (count I r)+count I r*Real.sqrt (1+Real.log ((2*k)/count I r))/Real.sqrt q))
    (margin:max (((2:ℝ)^(p-1))^2) (β^(2*p-1))+9*δ≤1)
    (error_ax:(2*(k:ℝ))^(p-1)*(s₀/(1-(1/2:ℝ)^p))≤δ)
    (error_tr:μ*(s₀/(1-(1/2:ℝ)^p))^2≤δ^2) :
    ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖ ≤ (∑ i∈I,i.1)^p := by
  classical
  let l:=floorScale n x
  let h:=fun r=>s₀≤((row I r).card:ℝ)
  let J:=keep I h
  let T:=keep I (fun r=>¬h r)
  let W:=∑ i∈I,i.1
  let M:=∑ i∈J,i.1
  let D:=s₀/(1-(1/2:ℝ)^p)
  have pp:0<p:=by linarith
  have Dp:0<D:=div_pos sp (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) pp))
  have mpos i (hi:i∈I):0 < i.1:=positive_levels _ (ladder_admissible n x xp).1 _ (inside _ hi)
  have Wp:0<W:=Finset.sum_pos (fun j hj=>mpos j hj) ne
  have hiT i (hi:i∈T) : i∈I := (Finset.mem_filter.mp hi).1
  have hiJ i (hi:i∈J) : i∈I := (Finset.mem_filter.mp hi).1
  have Mp:0≤M:=Finset.sum_nonneg (fun i hi=>(mpos i (hiJ i hi)).le)
  have WM:M+(∑ i∈T,i.1)=W:=Finset.sum_filter_add_sum_filter_not _ _ _
  have MT: M≤W := by linarith only [WM,Finset.sum_nonneg (fun i (hi:i∈T)=>(mpos i (hiT i hi)).le)]
  have hw:∀ i∈I,i.1 ≤ W := fun i hi=>Finset.single_le_sum (fun j hj=>(mpos j hj).le) hi
  have eq:T=keep I (fun r=>((row I r).card:ℝ)<s₀) := by ext i;simp [T,h,keep]
  have S:(∑ i∈T,i.1^p)≤D*W^p := by
    rw [eq];apply (low_mass_powers pp xp Wp sp.le I inside hw).trans_eq;dsimp only [D];ring
  have heavy:=crowded_levels hp p1 k0 xp E I inside light recv wbound
  have sparse:=sparse_axial k0 pp p1.le xp T (fun i hi=>inside i (hiT i hi)) S
  have split:=split_parts p l E I h
  have U:=Real.rpow_nonneg Wp.le p
  have axs:ax p l I≤(2:ℝ)^(p-1)*M^p+δ*W^p:=by
    rw [split.1]
    exact add_le_add heavy.1 (sparse.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right error_ax U))
  have trs:‖trn p l E I‖≤δ*M^p+‖trn p l E T‖ := by
    rw [split.2];exact (norm_add_le _ _).trans (add_le_add_right (heavy.2.trans (mul_le_mul_of_nonneg_right ηδ (Real.rpow_nonneg Mp _))) _)
  have A0:0≤ax p l I := Finset.sum_nonneg fun i hi=>by
    have c:=coeff_bounds pp p1.le (mpos i hi) (ladder_range xp (inside i hi)).1
    exact mul_nonneg (Real.rpow_nonneg (mpos i hi).le _) (mul_nonneg c.1 (by positivity))
  have g:=light_gram T (fun i=>anti (E i.1) i.2) (fun i=>i.1) (fun i=>scale (k:=k) p l i.1)
    hp μ0 (mul_nonneg β0 Wp.le) (mul_nonneg Dp.le U) (fun i hi=>(mpos i (hiT i hi)).le)
    (fun i hi=>nondominant i (hiT i hi)) (fun i hi=>scale_in_unit pp p1 k0 (mpos i (hiT i hi)) (ladder_range xp (inside i (hiT i hi))).1)
    (fun i hi=>(anti_norm (E i.1) (unit i.1 (inside i (hiT i hi))) i.2).le)
    (fun i hi j hj=>coh i (hiT i hi) j (hiT j hj))
    (W:=W-M) (by linarith only [WM]) S
  have G:‖trn p l E T‖^2≤(β*W)^(2*p-1)*(W-M)+(δ*W^p)^2 := by
    apply le_trans _ (add_le_add_left (by simpa [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right error_tr (sq_nonneg (W^p))) _)
    simpa only [trn,D,mul_pow,mul_assoc,one_div,mul_comm (scale (k:=k) p l _)] using g
  have N:=light_normalize hp β0 β1 (Real.rpow_nonneg (by norm_num : 0≤(2:ℝ)) _) (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith : p-1≤0))
    δ0 δ1 Wp Mp MT A0 (norm_nonneg _) (norm_nonneg _) margin axs trs G
  rw [actual_parts];apply (sq_le_sq₀ (norm_nonneg _) U).mp
  rw [cat_norm];exact N
end GS.Multiscale
