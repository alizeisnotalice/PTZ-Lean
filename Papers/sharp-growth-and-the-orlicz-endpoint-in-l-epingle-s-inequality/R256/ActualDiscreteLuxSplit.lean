import R256.ActualRandomLuxWindow

/-! Actual discrete Luxemburg partition subadditivity without requiring a
continuous interpolating path. Repeated endpoints after clamping are
removed exactly by a head-tail induction preserving every zero-diagonal
increment cost. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H]

theorem monotone_partition_remove_repetitions {α : Type*} [LinearOrder α]
    {n : ℕ} (π : Fin (n+1)→α) (hπ : Monotone π) :
    ∃ (k : ℕ) (ψ : Fin (k+1)→α),StrictMono ψ ∧ ψ 0=π 0 ∧ ψ (Fin.last k)=π (Fin.last n) ∧
      ∀ C : α→α→ℝ,(∀ x,C x x=0)→
        (∑ i : Fin n,C (π i.castSucc) (π i.succ))=∑ i : Fin k,C (ψ i.castSucc) (ψ i.succ) := by
  induction n with
  | zero =>
    refine ⟨0,π,?_,rfl,rfl,fun _ _=>rfl⟩
    intro i j hij
    rw [Fin.eq_zero i,Fin.eq_zero j] at hij
    exact False.elim (lt_irrefl _ hij)
  | succ n ih =>
    let τ := Fin.tail π
    have hτ : Monotone τ := fun i j hij=>hπ (Fin.succ_le_succ_iff.mpr hij)
    obtain ⟨k,ψ,hψ,hfirst,hlast,hcost⟩ := ih τ hτ
    have hsplit (C : α→α→ℝ) :
        (∑ i : Fin (n+1),C (π i.castSucc) (π i.succ))=
          C (π 0) (τ 0)+∑ i : Fin n,C (τ i.castSucc) (τ i.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero,τ,Fin.tail]
      simp only [Fin.succ_castSucc]
    have hhead : π 0≤τ 0 := hπ (Fin.zero_le _)
    rcases eq_or_lt_of_le hhead with hzero|hpos
    · refine ⟨k,ψ,hψ,hfirst.trans hzero.symm,?_,fun C hC=>?_⟩
      · simpa only [τ,Fin.tail,Fin.succ_last] using hlast
      · rw [hsplit,hzero,hC,zero_add,hcost C hC]
    · let ψ' : Fin (k+2)→α := Fin.cons (π 0) ψ
      have hψ' : StrictMono ψ' := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · simpa only [ψ',Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,←hfirst] using hpos
        · rw [←Fin.succ_castSucc]
          simpa only [ψ',Fin.cons_succ] using hψ (Fin.castSucc_lt_succ j)
      refine ⟨k+1,ψ',hψ',Fin.cons_zero _ _,?_,fun C hC=>?_⟩
      · simpa only [ψ',Fin.cons_last,τ,Fin.tail,Fin.succ_last] using hlast
      · rw [hsplit,hcost C hC,Fin.sum_univ_succ]
        simp only [ψ',Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,←Fin.succ_castSucc,hfirst]

def discreteIntervalLux (Φ : ℝ→ℝ) (m : ℕ→H) (a b : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ,⨆ π : Fin (n+1)→ℕ,if StrictMono π ∧ ∀ i,π i∈Icc a b
    then luxPartition Φ m π else 0

theorem discreteIntervalLux_mono (Φ : ℝ→ℝ) (m : ℕ→H) {a b c d : ℕ}
    (h : Icc a b⊆Icc c d) : discreteIntervalLux Φ m a b ≤ discreteIntervalLux Φ m c d := by
  unfold discreteIntervalLux
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with hπ
  · exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ.1,fun i=>h (hπ.2 i)⟩]))
  · exact bot_le

theorem discreteIntervalLux_mono_modular {Φ : ℝ→ℝ} (hΦ : MonotoneOn Φ (Ici 0))
    (hzero : Φ 0=0) (m : ℕ→H) {a b : ℕ} {t : ℝ} (ht : 0<t)
    {n : ℕ} (π : Fin (n+1)→ℕ) (hπ : Monotone π) (hI : ∀ i,π i∈Icc a b)
    (h : discreteIntervalLux Φ m a b<ENNReal.ofReal t) : modular Φ m π t≤1 := by
  obtain ⟨k,ψ,hψ,h0,hlast,hC⟩ := monotone_partition_remove_repetitions π hπ
  have hψI : ∀ i,ψ i∈Icc a b := by
    intro i
    exact ⟨(hI 0).1.trans (h0 ▸ hψ.monotone (Fin.zero_le i)),
      (hψ.monotone (Fin.le_last i)).trans (hlast ▸ (hI (Fin.last n)).2)⟩
  have hle : luxPartition Φ m ψ≤discreteIntervalLux Φ m a b := by
    unfold discreteIntervalLux
    exact le_iSup_of_le k (le_iSup_of_le ψ (by rw [if_pos ⟨hψ,hψI⟩]))
  have hs := sInf_lt_iff.mp (hle.trans_lt h)
  obtain ⟨v,⟨s,hs,hmod,rfl⟩,hlt⟩ := hs
  have hst := (ENNReal.ofReal_lt_ofReal_iff ht).mp hlt
  have he : modular Φ m π t=modular Φ m ψ t :=
    hC (fun a b=>Φ (‖m b-m a‖/t)) (fun _=>by simp [hzero])
  rw [he]
  exact (modular_antitone_pos Φ hΦ m ψ hs hst.le).trans hmod

theorem discreteIntervalLux_le_of_modular (Φ : ℝ→ℝ) (m : ℕ→H) {a b : ℕ}
  {t : ℝ} (ht : 0<t) (h : ∀ n (π : Fin (n+1)→ℕ),StrictMono π→(∀ i,π i∈Icc a b)→
    modular Φ m π t≤1) : discreteIntervalLux Φ m a b≤ENNReal.ofReal t := by
  unfold discreteIntervalLux
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with hπ
  · exact sInf_le ⟨t,ht,h n π hπ.1 hπ.2,rfl⟩
  · exact bot_le

/-- Genuine discrete time splitting with all jumps retained. -/
theorem discreteIntervalLux_subadditive (m : ℕ→H) {a b c : ℕ}
    (hab : a≤b) (hbc : b≤c) :
    discreteIntervalLux orliczPsi m a c ≤ discreteIntervalLux orliczPsi m a b+
      discreteIntervalLux orliczPsi m b c := by
  let U := discreteIntervalLux orliczPsi m a b
  let V := discreteIntervalLux orliczPsi m b c
  change discreteIntervalLux orliczPsi m a c≤U+V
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
  apply discreteIntervalLux_le_of_modular _ m (add_pos hx0 hy0)
  intro n π hπ hp
  let p := fun i=>min (π i) b
  let q := fun i=>max (π i) b
  have hpI (i : Fin (n+1)) : p i∈Icc a b := ⟨le_min (hp i).1 hab,min_le_right _ _⟩
  have hqI (i : Fin (n+1)) : q i∈Icc b c := ⟨le_max_right _ _,max_le (hp i).2 hbc⟩
  have hP := discreteIntervalLux_mono_modular actual_psi_monotone (by simp) m hx0 p
    (fun i j hij=>min_le_min_right _ (hπ.monotone hij)) hpI hx
  have hQ := discreteIntervalLux_mono_modular actual_psi_monotone (by simp) m hy0 q
    (fun i j hij=>max_le_max_right _ (hπ.monotone hij)) hqI hy
  let X := fun i : Fin n=>increment m p i
  let Y := fun i : Fin n=>increment m q i
  apply le_trans _ (psi_modular_triangle X Y (fun i=>norm_nonneg _) (fun i=>norm_nonneg _) hx0 hy0 hP hQ)
  apply Finset.sum_le_sum
  intro i hi
  apply actual_psi_monotone (show increment m π i/(x+y)∈Ici 0 from div_nonneg (norm_nonneg _) (add_pos hx0 hy0).le)
    (show (X i+Y i)/(x+y)∈Ici 0 from div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_pos hx0 hy0).le)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have H : m (π i.succ)-m (π i.castSucc)=
      (m (p i.succ)-m (p i.castSucc))+(m (q i.succ)-m (q i.castSucc)) := by
    rcases le_or_gt (π i.succ) b with ht|ht
    · have hs := (hπ.monotone (Fin.castSucc_le_succ i)).trans ht
      simp [p,q,min_eq_left ht,min_eq_left hs,max_eq_right ht,max_eq_right hs]
    · rcases le_or_gt b (π i.castSucc) with hs|hs
      · have hj := hs.trans (hπ.monotone (Fin.castSucc_le_succ i))
        simp [p,q,min_eq_right hj,min_eq_right hs,max_eq_left hj,max_eq_left hs]
      · simp only [p,q,min_eq_right ht.le,min_eq_left hs.le,max_eq_left ht.le,max_eq_right hs.le]
        abel
  unfold increment X Y
  rw [H]
  exact norm_add_le _ _

end
end R256.Actual
