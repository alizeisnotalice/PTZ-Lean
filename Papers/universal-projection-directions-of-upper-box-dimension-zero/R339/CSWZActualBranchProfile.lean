import R339.CSWZBranchAffineInterpolation
import R339.CSWZKatzTaoThinning
namespace R339.CSWZ
open R339.Actual Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 4000000

def macroLog (B:ℕ):ℝ:=(B:ℝ)*Real.log 2
def cubeBranchLog {d:ℕ}(B:ℕ)(P:Finset (Param d))(i:ℕ):ℝ:=
  Real.log ((cubeParent B i P).card:ℝ)/macroLog B

lemma macroLog_pos {B:ℕ}(hB:0<B):0 < macroLog B:=mul_pos (Nat.cast_pos.mpr hB) (Real.log_pos (by norm_num))
lemma baseScale_log (B n:ℕ):Real.log (baseScale B n)=-(macroLog B)*(n:ℝ):=by
  unfold baseScale dyScale macroLog
  rw [Real.log_pow,Real.log_inv]
  push_cast
  ring

lemma cubeBranchLog_step {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    (hHalf:∀p∈P,∀i,0≤p i∧p i<1){i:ℕ}(hi:i<n):
    0≤cubeBranchLog B P (i+1)-cubeBranchLog B P i∧cubeBranchLog B P (i+1)-cubeBranchLog B P i≤(d:ℝ):=by
  have hP:=cubeUniform_nonempty hU
  have hPi:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  obtain ⟨R,hR,hFib⟩:=(cubeUniform_levels hPg hU).2 i hi
  obtain ⟨u,hu⟩:=hP.image (snap (baseScale B i))
  have HU:=cubeChildren_count_bound (cubeParent_grid B (i+1) P) (cubeParent_half hHalf) u
    (by rw [cubeParent_nested (Nat.le_succ i)];exact hu)
  rw [hFib u hu] at HU
  have hStep:(cubeParent B (i+1) P).card=(cubeParent B i P).card*R:=by
    rw [cubeChildren_card_sum B i,cubeParent_nested (Nat.le_succ i),Finset.sum_congr rfl (fun u hu=>hFib u hu)]
    simp
  have hR0:0<(R:ℝ):=by exact_mod_cast hR
  have hR1:1≤(R:ℝ):=by exact_mod_cast (Nat.succ_le_of_lt hR)
  have hRU':(R:ℝ)≤(((2:ℝ)^B)^d):=by exact_mod_cast HU
  have hE:cubeBranchLog B P (i+1)-cubeBranchLog B P i=Real.log (R:ℝ)/macroLog B:=by
    unfold cubeBranchLog
    rw [hStep,Nat.cast_mul,Real.log_mul hPi.ne' hR0.ne']
    ring
  rw [hE]
  refine ⟨div_nonneg (Real.log_nonneg hR1) (macroLog_pos hB).le,?_⟩
  apply (div_le_iff₀ (macroLog_pos hB)).mpr
  have H:=Real.log_le_log hR0 hRU'
  rw [Real.log_pow,Real.log_pow] at H
  unfold macroLog
  simpa [mul_assoc] using H

/-- Actual continuous branching profile in the source dimension d,
with exact integer logarithms and Lipschitz slope at every real scale. -/
theorem actual_cube_branch_profile {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    (hHalf:∀p∈P,∀i,0≤p i∧p i<1):
    let f:=branchLine (clampBranch n (cubeBranchLog B P))
    Monotone f∧LipschitzWith (d:ℝ≥0) f∧f 0=0∧
      (∀i≤n,f (i:ℝ)=cubeBranchLog B P i)∧
      f n=Real.log (P.card:ℝ)/macroLog B:=by
  let f:=branchLine (clampBranch n (cubeBranchLog B P))
  have H:=finite_branchLine_actual n (cubeBranchLog B P) (d:ℝ≥0)
    (fun i hi=>by simpa only [NNReal.coe_natCast] using cubeBranchLog_step hB hPg hU hHalf hi)
  have h0:f 0=0:=by
    have H0:=H.2.2 0 (Nat.zero_le n)
    rw [Nat.cast_zero] at H0
    unfold f
    rw [H0,cubeBranchLog,cubeParent_zero_card (cubeUniform_nonempty hU) hHalf]
    simp
  refine ⟨H.1,H.2.1,h0,H.2.2,?_⟩
  rw [H.2.2 n le_rfl,cubeBranchLog,cubeParent_id hPg]

lemma cubeBranchLog_frostman {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {t C:ℝ}(hC:0<C)(hF:LiteralGridFrostman (baseScale B n) t C (B*n) P):
    ∀i≤n,t*(i:ℝ)-Real.log C/macroLog B≤cubeBranchLog B P i:=by
  intro i hi
  have H:=uniform_frostman_coarse_count hPg hU hC hF hi
  have hCard:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P (cubeUniform_nonempty hU) (n:=i)
  have HL:=Real.log_le_log (by norm_num:0<(1:ℝ)) H
  rw [Real.log_one,Real.log_mul (mul_ne_zero hC.ne' (Real.rpow_pos_of_pos (baseScale_pos B i) t).ne') hCard.ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos (baseScale_pos B i) t).ne',Real.log_rpow (baseScale_pos B i),baseScale_log] at HL
  unfold cubeBranchLog
  apply (le_div_iff₀ (macroLog_pos hB)).mpr
  rw [sub_mul,div_mul_cancel₀ _ (macroLog_pos hB).ne']
  nlinarith only [HL]

lemma cubeBranchLog_KT_tail {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {t C:ℝ}(hC:0<C)(hKT:LiteralGridKatzTao (baseScale B n) t C (B*n) P):
    ∀i≤n,cubeBranchLog B P n-cubeBranchLog B P i≤t*((n:ℝ)-(i:ℝ))+Real.log C/macroLog B:=by
  intro i hi
  have hP:=cubeUniform_nonempty hU
  obtain ⟨u,hu⟩:=hP.image (snap (baseScale B i))
  obtain ⟨v,hv⟩:=cubeParent_grid B i P u hu
  have hRatio:=descendant_ratio hPg hU hi le_rfl hu
  rw [hv,desc_eq_filter_grid,cubeParent_id hPg] at hRatio
  have HK:=hKT (B*i) (Nat.mul_le_mul_left _ hi) v
  rw [gridPoint_card (baseScale_pos B n) (gridPoint_subset hPg (Finset.filter_subset _ _))] at HK
  change ((P.filter fun x=>x∈gridCell (baseScale B i) v).card:ℝ)≤C*(baseScale B i/baseScale B n)^t at HK
  rw [hRatio] at HK
  have hN:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hI:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast (parentCard_pos P hP (n:=i))
  have hLog:=Real.log_le_log (div_pos hN hI) HK
  rw [Real.log_div hN.ne' hI.ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos (div_pos (baseScale_pos B i) (baseScale_pos B n)) t).ne',
      Real.log_rpow (div_pos (baseScale_pos B i) (baseScale_pos B n)),
      Real.log_div (baseScale_pos B i).ne' (baseScale_pos B n).ne',baseScale_log,baseScale_log] at hLog
  unfold cubeBranchLog
  rw [cubeParent_id hPg,←sub_div]
  apply (div_le_iff₀ (macroLog_pos hB)).mpr
  rw [add_mul,div_mul_cancel₀ _ (macroLog_pos hB).ne']
  nlinarith only [hLog]

end
end R339.CSWZ
