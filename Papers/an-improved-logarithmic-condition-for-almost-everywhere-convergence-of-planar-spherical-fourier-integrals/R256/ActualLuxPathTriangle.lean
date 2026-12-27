import R256.ActualWeightedExhausted

/-! Actual critical Luxemburg path triangle, translation invariance and
discrete total-variation domination. These are useful for the direct
finite-martingale Gundy route to the missing unweighted weak bound. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

theorem discreteIntervalLux_add_paths (m z : ℕ→H) (a b : ℕ) :
    discreteIntervalLux orliczPsi (fun t=>m t+z t) a b≤
      discreteIntervalLux orliczPsi m a b+discreteIntervalLux orliczPsi z a b := by
  let U := discreteIntervalLux orliczPsi m a b
  let V := discreteIntervalLux orliczPsi z a b
  change discreteIntervalLux orliczPsi (fun t=>m t+z t) a b≤U+V
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  have hU := (ENNReal.add_lt_top.mp hfin).1.ne
  have hV := (ENNReal.add_lt_top.mp hfin).2.ne
  let x := U.toReal+(ε:ℝ)/2
  let y := V.toReal+(ε:ℝ)/2
  have hx0 : 0<x := by dsimp [x]; positivity
  have hy0 : 0<y := by dsimp [y]; positivity
  have hx : U<ENNReal.ofReal x := by
    rw [←ENNReal.ofReal_toReal hU]
    exact (ENNReal.ofReal_lt_ofReal_iff hx0).2 (by dsimp [x]; exact lt_add_of_pos_right _ (by positivity))
  have hy : V<ENNReal.ofReal y := by
    rw [←ENNReal.ofReal_toReal hV]
    exact (ENNReal.ofReal_lt_ofReal_iff hy0).2 (by dsimp [y]; exact lt_add_of_pos_right _ (by positivity))
  have heq : ENNReal.ofReal (x+y)=U+V+ε := by
    rw [show x+y=U.toReal+V.toReal+(ε:ℝ) by dsimp [x,y]; ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hU,ENNReal.ofReal_toReal hV,ENNReal.ofReal_coe_nnreal]
  rw [←heq]
  apply discreteIntervalLux_le_of_modular _ _ (add_pos hx0 hy0)
  intro n π hπ hmem
  have hP := discreteIntervalLux_mono_modular actual_psi_monotone (by simp) m hx0 π hπ.monotone hmem hx
  have hQ := discreteIntervalLux_mono_modular actual_psi_monotone (by simp) z hy0 π hπ.monotone hmem hy
  let X := fun i : Fin n=>increment m π i
  let Y := fun i : Fin n=>increment z π i
  apply le_trans _ (psi_modular_triangle X Y (fun i=>norm_nonneg _) (fun i=>norm_nonneg _) hx0 hy0 hP hQ)
  apply Finset.sum_le_sum
  intro i hi
  apply actual_psi_monotone
    (show increment (fun t=>m t+z t) π i/(x+y)∈Ici 0 from div_nonneg (norm_nonneg _) (add_pos hx0 hy0).le)
    (show (X i+Y i)/(x+y)∈Ici 0 from div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_pos hx0 hy0).le)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold increment X Y
  rw [show (m (π i.succ)+z (π i.succ))-(m (π i.castSucc)+z (π i.castSucc))=
      (m (π i.succ)-m (π i.castSucc))+(z (π i.succ)-z (π i.castSucc)) by abel]
  exact norm_add_le _ _

theorem discreteIntervalLux_translate (m : ℕ→H) (c:H) (a b:ℕ) :
    discreteIntervalLux orliczPsi (fun t=>m t+c) a b=discreteIntervalLux orliczPsi m a b := by
  unfold discreteIntervalLux
  congr with n
  congr with π
  split_ifs
  · simp [luxPartition,modular,increment,add_sub_add_right_eq_sub]
  · rfl

theorem discreteIntervalLux_le_totalVariation (m : ℕ→H) (N : ℕ) :
    discreteIntervalLux orliczPsi m 0 N≤ENNReal.ofReal (∑ n ∈ Finset.range N,‖m (n+1)-m n‖) := by
  have H := discreteIntervalLux_sum_blocks m (fun i:Fin (N+1)=>i.val) (fun _ _ h=>h)
  change discreteIntervalLux orliczPsi m 0 N≤
    ∑ i : Fin N,discreteIntervalLux orliczPsi m i.val (i.val+1) at H
  apply H.trans
  have H' := Finset.sum_le_sum (fun (i : Fin N) (_ : i∈Finset.univ)=>discreteIntervalLux_adjacent_le m i.val)
  apply H'.trans
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _),Fin.sum_univ_eq_sum_range (fun n=>‖m (n+1)-m n‖) N]
end
end R256.Actual
