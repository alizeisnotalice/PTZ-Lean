import Gilbert.PhysicalLightParts
noncomputable section
open scoped BigOperators
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
theorem crowded_levels {k q n:ℕ} {p x s₀ η:ℝ} (hp:1/2<p) (p1:p<1) (k0:0<k) (xp:0<x)
    (E:ℝ→Fin k→Space q) (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x)
    (light:∀ r∈ladder n x,occupancy I r≤1/2)
    (recv:Receiver p x (2*k) q 4 η s₀ n)
    (wbound:∀ r∈ladder n x,rowNorm E I r≤4*(Real.sqrt (count I r)+count I r*Real.sqrt (1+Real.log ((2*k)/count I r))/Real.sqrt q)) :
    let J:=keep I (fun r=>s₀≤((row I r).card:ℝ))
    let W:=∑ i∈J,i.1
    ax p (floorScale n x) J≤(2:ℝ)^(p-1)*W^p ∧ ‖trn p (floorScale n x) E J‖≤η*W^p := by
  classical
  let h:=fun r=>s₀≤((row I r).card:ℝ)
  let J:=keep I h
  let W:=∑ i∈J,i.1
  let K:=2*(k:ℝ)
  have Kp:0<K := by dsimp only [K];positivity
  have pp:0<p:=by linarith
  have insideJ i (hi:i∈J):i.1∈ladder n x := inside i (Finset.mem_filter.mp hi).1
  have φ (r:ℝ)(hr:r∈ladder n x):occupancy J r∈Set.Icc (0:ℝ) (1/2) := by
    change occupancy (keep I h) r∈_;rw [occupancy_keep];split_ifs;exact ⟨(occupancy_range k0 _ _).1,light _ hr⟩;norm_num
  have F0:0≤selected (occupancy J) (ladder n x) := (selected_bounds _ _ (ladder_admissible n x xp).1 (fun r _=>occupancy_range k0 _ _)).1
  have Wf:W=K*selected (occupancy J) (ladder n x) := row_mass k0 xp J insideJ
  have W0:0≤W := Wf.symm ▸ mul_nonneg Kp.le F0
  have parts:=parts_eq k0 pp xp E J insideJ
  refine ⟨?_,?_⟩
  · change ax p (floorScale n x) J≤(2:ℝ)^(p-1)*W^p
    rw [parts.1,Wf,Real.mul_rpow Kp.le F0,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (light_axial pp p1 _ (ladder_admissible n x xp).1 _ φ) (Real.rpow_nonneg Kp.le _)
  · let c:=fun r=>((row I r).card:ℝ)
    have cr (r:ℝ):c r∈Set.Icc (0:ℝ) K := by
      refine ⟨Nat.cast_nonneg _,?_⟩
      rw [show c r=K*occupancy I r from row_card_eq k0 I r]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (occupancy_range k0 I r).2 Kp.le
    have ss (r:ℝ):count I r≤c r := by dsimp only [count,c];exact_mod_cast (le_trans (mask_card (row I r)) (min_le_left _ _))
    have loc r (hr:r∈ladder n x) (hh:h r):r*c r≤W := by
      rw [Wf,show c r=K*occupancy I r from row_card_eq k0 I r,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ Kp.le
      have t:=individual_budget xp (occupancy J) (fun a _=>(occupancy_range k0 _ _).1) hr
      have eq:occupancy J r=occupancy I r:=by rw [show J=keep I h from rfl,occupancy_keep,if_pos hh]
      rwa [eq] at t
    have cap r (hr:r∈ladder n x) : rowNorm E I r≤4*(Real.sqrt (c r)+c r*Real.sqrt (1+Real.log (K/c r))/Real.sqrt q) := by
      apply (wbound r hr).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num : 0≤(4:ℝ))
      exact add_le_add (Real.sqrt_le_sqrt (ss _)) (div_le_div_of_nonneg_right (monotone_entropy_envelope (Nat.cast_nonneg _) (ss _) (cr _).2) (Real.sqrt_nonneg _))
    have res:=receive_mask pp xp Kp W0 recv h c (rowNorm E I) (fun r _ _=>cr r) (fun _ _ t=>t) loc (fun r hr _=>cap r hr)
    rw [map_sum_finset _ (ladder_nodup _ xp)] at res
    change ‖trn p (floorScale n x) E J‖≤η*W^p
    rw [parts.2]
    apply (norm_sum_le _ _).trans ((Finset.sum_le_sum _).trans res)
    intro r hr;have mem:=List.mem_toFinset.mp hr
    have range:=scale_in_unit (k:=k) pp p1 k0 (positive_levels _ (ladder_admissible _ _ xp).1 _ mem) (ladder_range xp mem).1
    have rp:=Real.rpow_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 _ mem).le p
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg rp range.1),mul_assoc,show J=keep I h from rfl,row_keep]
    split_ifs with yes
    · exact mul_le_mul_of_nonneg_left (by simpa [rowNorm] using mul_le_mul_of_nonneg_right range.2 (norm_nonneg (∑ j∈row I r,anti (E r) j))) rp
    · simp
end GS.Multiscale
