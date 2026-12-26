import R324.ActualSquareAverageLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma adaptiveHeld_zero (a:ℕ→ℝ)(k:ℕ):adaptiveHeld a 0 k=a k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [adaptiveHeld,zero_mul,ih]
    split_ifs with h
    · rfl
    · exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_not_gt h) (abs_nonneg _)))).symm
lemma adaptiveResetSquare_zero (a:ℕ→ℝ)(k:ℕ):
    adaptiveResetSquare a 0 (k+1)=(a (k+1)-a k)^2:=by
  unfold adaptiveResetSquare
  rw [if_neg (by omega),Nat.add_sub_cancel,adaptiveHeld_zero,zero_mul]
  split_ifs with h
  · rfl
  · rw [abs_eq_zero.mp (le_antisymm (le_of_not_gt h) (abs_nonneg _))]
    norm_num
lemma adaptiveCompleted_zero_coeff (a:ℕ→ℝ)(N:ℕ):
    adaptiveCompletedEnergy a 0 N=∑k∈Finset.range N,(a (k+1)-a k)^2:=by
  induction N with
  | zero=>simp [adaptiveCompleted_zero]
  | succ N ih=>rw [adaptiveCompleted_step,ih,adaptiveResetSquare_zero,Finset.sum_range_succ]
lemma actual_step_squareMoment (a:ℕ→ℝ)(N:ℕ){p:ℝ}(hp:0≤p):
    squareMoment (fun i:Fin N=>a (i.val+1)-a i.val) p=ENNReal.ofReal ((adaptiveCompletedEnergy a 0 N)^(p/2)):=by
  unfold squareMoment
  rw [adaptiveCompleted_zero_coeff,←ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _),ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg _) (by positivity)]
  congr 2
  rw [Finset.sum_range]
  simp [Real.norm_eq_abs,sq_abs]
theorem actual_heatPath_square_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M p:ℝ}(hM:∀x,|g x|≤M)(hp:1<p):
    (∫⁻z,squareMoment (fun i:Fin (n+1)=>heatPath s g (i.val+1) z-heatPath s g i.val z) p ∂gaussianPathMeasure n s)≤
      heatAdaptiveLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have he:∀z:Plane×(Fin (n+1)→Plane),squareMoment (fun i:Fin (n+1)=>heatPath s g (i.val+1) z-heatPath s g i.val z) p=
      ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) 0 (n+1))^(p/2)):=
    fun z=>actual_step_squareMoment (fun i=>heatPath s g i z) (n+1) (show 0≤p by linarith)
  simp_rw [he]
  exact actual_heatPath_adaptive_completed_Lp s hs hmg hg hM (c:=0) (by norm_num) hp

end
end R324
