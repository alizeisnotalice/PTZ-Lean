import R256.ActualDiscreteLuxSplit

/-! Genuine discrete sparse path decomposition for the critical gauge.
The pre-stop paths, crossing increments and active stopping-node budgets
are the actual Luxemburg seminorm, not scalar placeholder quantities. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

theorem discreteIntervalLux_same (m : ℕ→H) (a : ℕ) : discreteIntervalLux orliczPsi m a a=0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  change discreteIntervalLux orliczPsi m a a≤(0:ℝ≥0∞)+ε
  rw [zero_add,←ENNReal.ofReal_coe_nnreal]
  apply discreteIntervalLux_le_of_modular _ m (by exact_mod_cast hε)
  intro n π hπ hmem
  have he (i : Fin (n+1)) : π i=a := le_antisymm (hmem i).2 (hmem i).1
  simp [modular,increment,he]

theorem psi_one_le : orliczPsi 1≤1 :=
  (orliczPsi_le one_pos).trans (by simp; exact (inv_le_one₀ (orliczL_pos one_pos)).mpr (one_le_orliczL one_pos))

theorem discreteIntervalLux_adjacent_le (m : ℕ→H) (a : ℕ) :
    discreteIntervalLux orliczPsi m a (a+1)≤ENNReal.ofReal ‖m (a+1)-m a‖ := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
  let t := ‖m (a+1)-m a‖+(ε:ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  apply discreteIntervalLux_le_of_modular _ m ht
  intro n π hπ hmem
  let e : Fin (n+1)→Fin 2 := fun i=>⟨π i-a,by have H := (hmem i).2; omega⟩
  have hei : Function.Injective e := by
    intro i j h
    apply hπ.injective
    have H := congrArg Fin.val h
    change π i-a=π j-a at H
    have hi := (hmem i).1
    have hj := (hmem j).1
    omega
  have hcard := Fintype.card_le_of_injective e hei
  simp only [Fintype.card_fin] at hcard
  have hn : n≤1 := by omega
  have hcost (i : Fin n) : orliczPsi (increment m π i/t)≤1 := by
    have hstrict := hπ (Fin.castSucc_lt_succ i)
    have hi := hmem i.castSucc
    have hj := hmem i.succ
    have hi0 := hi.1
    have hj1 := hj.2
    have hi' : π i.castSucc=a := by omega
    have hj' : π i.succ=a+1 := by omega
    unfold increment
    rw [hi',hj']
    apply (actual_psi_monotone (show ‖m (a+1)-m a‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le) (by norm_num) ?_).trans psi_one_le
    exact (div_le_one ht).2 (by dsimp [t]; linarith [show 0≤(ε:ℝ) by positivity])
  unfold modular
  calc
    _ ≤ ∑ _i : Fin n,(1:ℝ) := Finset.sum_le_sum (fun i _=>hcost i)
    _ ≤ 1 := by simp; exact_mod_cast hn

theorem discreteIntervalLux_sum_blocks (m : ℕ→H) {n : ℕ} (s : Fin (n+1)→ℕ)
    (hs : Monotone s) :
    discreteIntervalLux orliczPsi m (s 0) (s (Fin.last n))≤
      ∑ i : Fin n,discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ) := by
  induction n with
  | zero => simp [Fin.eq_zero,discreteIntervalLux_same]
  | succ n ih =>
    let τ := Fin.tail s
    have hτ : Monotone τ := fun i j hij=>hs (Fin.succ_le_succ_iff.mpr hij)
    have hstep := discreteIntervalLux_subadditive m (hs (Fin.zero_le (0:Fin (n+1)).succ))
      (hs (Fin.le_last (0:Fin (n+1)).succ))
    rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero,←Fin.succ_castSucc]
    apply le_trans hstep
    apply add_le_add_left _ _
    simpa only [τ,Fin.tail,Fin.succ_last] using ih τ hτ

/-- Literal pathwise sparse domination, on actual increasing active nodes.
The first term stops just before the next crossing; the overshoot is paid
by the next active node exactly once. -/
theorem actual_sparse_path_bound (m : ℕ→H) (F : ℕ→ℝ) (hF : ∀ n,0≤F n)
    (hMF : ∀ n,‖m n‖≤F n) {K : ℝ} (hK : 0≤K) {N k : ℕ}
    (s : Fin (k+1)→ℕ) (hs : StrictMono s) (h0 : s 0=0) (hN : s (Fin.last k)≤N)
    (hpre : ∀ i : Fin k,discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ-1)≤
        ENNReal.ofReal (K*F (s i.castSucc)))
    (hmax : ∀ i : Fin k,F (s i.succ-1)≤K*F (s i.castSucc))
    (hlast : discreteIntervalLux orliczPsi m (s (Fin.last k)) N≤ENNReal.ofReal (K*F (s (Fin.last k)))) :
    discreteIntervalLux orliczPsi m 0 N≤ENNReal.ofReal ((2*K+1)*∑ i : Fin (k+1),F (s i)) := by
  have hblocks (i : Fin k) : discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ)≤
      ENNReal.ofReal (2*K*F (s i.castSucc)+F (s i.succ)) := by
    have hstrict := hs (Fin.castSucc_lt_succ i)
    have hpred : s i.castSucc≤s i.succ-1 := by omega
    have hsucc : s i.succ-1+1=s i.succ := by omega
    have hadj := discreteIntervalLux_adjacent_le m (s i.succ-1)
    rw [hsucc] at hadj
    have htri : ‖m (s i.succ)-m (s i.succ-1)‖≤F (s i.succ)+K*F (s i.castSucc) :=
      (norm_sub_le _ _).trans (add_le_add (hMF _) ((hMF _).trans (hmax i)))
    calc
      _ ≤ discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ-1)+
          discreteIntervalLux orliczPsi m (s i.succ-1) (s i.succ) :=
        discreteIntervalLux_subadditive m hpred (Nat.sub_le _ _)
      _ ≤ ENNReal.ofReal (K*F (s i.castSucc))+ENNReal.ofReal ‖m (s i.succ)-m (s i.succ-1)‖ :=
        add_le_add (hpre i) hadj
      _ = ENNReal.ofReal (K*F (s i.castSucc)+‖m (s i.succ)-m (s i.succ-1)‖) := by
        rw [ENNReal.ofReal_add (mul_nonneg hK (hF _)) (norm_nonneg _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have hsum : discreteIntervalLux orliczPsi m 0 N≤
      (∑ i : Fin k,ENNReal.ofReal (2*K*F (s i.castSucc)+F (s i.succ)))+
        ENNReal.ofReal (K*F (s (Fin.last k))) := by
    have hmain := discreteIntervalLux_sum_blocks m s hs.monotone
    have hstep := discreteIntervalLux_subadditive m (hs.monotone (Fin.zero_le (Fin.last k))) hN
    rw [h0] at hmain hstep
    exact hstep.trans (add_le_add (hmain.trans (Finset.sum_le_sum (fun i _=>hblocks i))) hlast)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>add_nonneg (mul_nonneg (by positivity) (hF _)) (hF _)),
    ←ENNReal.ofReal_add (Finset.sum_nonneg (fun i _=>add_nonneg (mul_nonneg (by positivity) (hF _)) (hF _)))
      (mul_nonneg hK (hF _))] at hsum
  apply hsum.trans
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have hs0 := Fin.sum_univ_castSucc (fun i=>F (s i))
  have hs1 := Fin.sum_univ_succ (fun i=>F (s i))
  have he : (∑ i : Fin k,F (s i.succ))≤∑ i : Fin (k+1),F (s i) := by linarith [hF (s 0)]
  calc
    _ ≤ 2*K*(∑ i : Fin k,F (s i.castSucc))+ (∑ i : Fin (k+1),F (s i)) +
        (2*K)*F (s (Fin.last k)) := by nlinarith [mul_nonneg hK (hF (s (Fin.last k)))]
    _ = _ := by rw [hs0]; ring

end
end R256.Actual
