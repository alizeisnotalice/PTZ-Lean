import R256.ActualShortLux

/-! Actual rational partition equality on a continuous real-time path and
measurability with only deterministic rational-time measurability. This
supplies adaptedness of the paper's true accumulated Luxemburg process. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

def rationalIntervalLux (Φ : ℝ→ℝ) (m : ℝ→H) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ,⨆ q : Fin (n+1)→ℚ,
    if StrictMono q ∧ ∀ i,(q i:ℝ)∈Icc a b
    then continuousLuxPartition Φ m (fun i=>(q i:ℝ)) else 0

theorem rational_approx_in_interval {a b x : ℝ} (hab : a<b) (hx : x∈Icc a b) :
    ∃ q : ℕ→ℚ,(∀ j,(q j:ℝ)∈Ioo a b) ∧ Tendsto (fun j=>(q j:ℝ)) atTop (𝓝 x) := by
  let S := (fun q : ℚ=>(q:ℝ)) '' {q : ℚ | (q:ℝ)∈Ioo a b}
  have hxS : x∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hlt : max a (x-ε) < min b (x+ε) := lt_min
      (max_lt hab (by linarith [hx.2]))
      (max_lt (by linarith [hx.1]) (by linarith))
    obtain ⟨q,hql,hqr⟩ := exists_rat_btwn hlt
    refine ⟨q,⟨q,⟨(le_max_left ..).trans_lt hql,hqr.trans_le (min_le_left ..)⟩,rfl⟩,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor
    · linarith [hqr.trans_le (min_le_right ..)]
    · linarith [(le_max_right a (x-ε)).trans_lt hql]
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hxS
  choose q hq hqu using hu
  refine ⟨q,hq,?_⟩
  convert hlim using 1
  funext i
  exact hqu i

theorem actual_continuous_partition_modular_of_lt (Φ : ℝ→ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℝ→H) {n : ℕ} (π : Fin (n+1)→ℝ) {t : ℝ} (ht : 0<t)
    (h : continuousLuxPartition Φ m π<ENNReal.ofReal t) :
    (∑ i : Fin n,Φ (‖m (π i.succ)-m (π i.castSucc)‖/t))≤1 := by
  unfold continuousLuxPartition at h
  obtain ⟨v,⟨s,hs,hS,rfl⟩,hvs⟩ := sInf_lt_iff.mp h
  have hst := (ENNReal.ofReal_lt_ofReal_iff ht).mp hvs
  apply le_trans _ hS
  apply Finset.sum_le_sum
  intro i hi
  apply hΦ (div_nonneg (norm_nonneg _) ht.le) (div_nonneg (norm_nonneg _) hs.le)
  exact div_le_div_of_nonneg_left (norm_nonneg _) hs hst.le

theorem intervalLux_eq_rational (m : ℝ→H) {a b : ℝ} (hab : a<b)
    (hm : ContinuousOn m (Icc a b)) :
    intervalLux orliczPsi m a b=rationalIntervalLux orliczPsi m a b := by
  apply le_antisymm
  · let R := rationalIntervalLux orliczPsi m a b
    change intervalLux orliczPsi m a b≤R
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hR
    let t := R.toReal+(ε:ℝ)
    have ht : 0<t := by dsimp [t]; positivity
    have htR : R<ENNReal.ofReal t := by
      rw [←ENNReal.ofReal_toReal hR.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff ht).2 (lt_add_of_pos_right _ (by positivity))
    have heq : ENNReal.ofReal t=R+ε := by
      unfold t
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hR.ne,ENNReal.ofReal_coe_nnreal]
    rw [←heq]
    apply intervalLux_le_of_partitions_modular _ m ht
    intro n π hπ hmem
    choose q hq hlim using fun i : Fin (n+1)=>rational_approx_in_interval hab (hmem i)
    let p := fun j i=>(q i j:ℝ)
    have hpI (j : ℕ) (i : Fin (n+1)) : p j i∈Icc a b := ⟨(hq i j).1.le,(hq i j).2.le⟩
    have hpm : ∀ᶠ j in atTop,StrictMono (p j) := by
      change ∀ᶠ j : ℕ in atTop,∀ i l : Fin (n+1),i<l→p j i<p j l
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro l
      by_cases hil : i<l
      · exact ((hlim i).eventually_lt (hlim l) (hπ hil)).mono (fun j H _=>H)
      · exact Eventually.of_forall (fun _ H=>False.elim (hil H))
    have hQ (j : ℕ) (hj : StrictMono (p j)) :
        continuousLuxPartition orliczPsi m (p j)≤R := by
      let z := fun i : Fin (n+1)=>q i j
      have hz : StrictMono z := by
        intro i l hil
        have H := hj hil
        change (q i j:ℝ)<(q l j:ℝ) at H
        change q i j<q l j
        exact_mod_cast H
      unfold R rationalIntervalLux
      exact le_iSup_of_le n (le_iSup_of_le z (by rw [if_pos ⟨hz, hpI j⟩]))
    have hmlim (i : Fin (n+1)) : Tendsto (fun j=>m (p j i)) atTop (𝓝 (m (π i))) :=
      (hm _ (hmem i)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim i,Eventually.of_forall (fun j=>hpI j i)⟩)
    have hsum : Tendsto (fun j=>∑ i : Fin n,orliczPsi (‖m (p j i.succ)-m (p j i.castSucc)‖/t))
        atTop (𝓝 (∑ i : Fin n,orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/t))) := by
      apply tendsto_finset_sum
      intro i hi
      have hh := ((hmlim i.succ).sub (hmlim i.castSucc)).norm.div_const t
      exact (continuousOn_psi _ (show ‖m (π i.succ)-m (π i.castSucc)‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall (fun j=>show ‖m (p j i.succ)-m (p j i.castSucc)‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le)⟩)
    exact le_of_tendsto hsum (hpm.mono (fun j hj=>actual_continuous_partition_modular_of_lt
      _ actual_psi_monotone m (p j) ht ((hQ j hj).trans_lt htR)))
  · unfold rationalIntervalLux intervalLux
    refine iSup_le (fun n=>iSup_le (fun q=>?_))
    split_ifs with hq
    · let π := fun i : Fin (n+1)=>(q i:ℝ)
      have hπ : StrictMono π := by
        intro i j hij
        change (q i:ℝ)<(q j:ℝ)
        exact_mod_cast hq.1 hij
      exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ,hq.2⟩]))
    · exact bot_le

theorem intervalLux_eq_zero_of_le (m : ℝ→H) {a b : ℝ} (hab : b≤a) :
    intervalLux orliczPsi m a b=0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  change intervalLux orliczPsi m a b≤(0:ℝ≥0∞)+ε
  rw [zero_add,←ENNReal.ofReal_coe_nnreal]
  apply intervalLux_le_of_partitions_modular _ m (by exact_mod_cast hε)
  intro n π hπ hmem
  have he (i : Fin (n+1)) : π i=a := le_antisymm ((hmem i).2.trans hab) (hmem i).1
  simp [he]

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

def partitionSample (π : Fin (n+1)→ℝ) (m : ℝ→H) (k : ℕ) : H :=
  m (π ⟨min k n,Nat.lt_succ_of_le (min_le_right _ _)⟩)

theorem continuousLuxPartition_eq_sample {n : ℕ} (π : Fin (n+1)→ℝ)
    (Φ : ℝ→ℝ) (m : ℝ→H) :
    continuousLuxPartition Φ m π=luxPartition Φ (partitionSample π m) (n:=n) (fun i=>i.val) := by
  unfold continuousLuxPartition luxPartition modular increment partitionSample
  have hmin (i : Fin (n+1)) : min i.val n=i.val := min_eq_left (Nat.le_of_lt_succ i.isLt)
  have hs (i : Fin n) : min (i.val+1) n=i.val+1 := min_eq_left i.isLt
  simp [hmin,hs,Fin.succ,Fin.castSucc] <;> rfl

theorem measurable_continuousLuxPartition_psi {n : ℕ} (π : Fin (n+1)→ℝ)
    (m : ℝ→Ω→H) (hm : ∀ i,Measurable (m (π i))) :
    Measurable (fun ω=>continuousLuxPartition orliczPsi (fun t=>m t ω) π) := by
  simp only [continuousLuxPartition_eq_sample,←psiAlpha_one_eq]
  exact measurable_luxPartition_PsiAlpha (α:=1) (by norm_num)
    (fun k ω=>partitionSample π (fun t=>m t ω) k) (n:=n) (fun i=>i.val) (fun k=>hm _)

theorem measurable_rationalIntervalLux_psi (m : ℝ→Ω→H) (a b : ℝ)
    (hm : ∀ r : ℚ,(r:ℝ)∈Icc a b→Measurable (m r)) :
    Measurable (fun ω=>rationalIntervalLux orliczPsi (fun t=>m t ω) a b) := by
  unfold rationalIntervalLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro q
  by_cases hq : StrictMono q ∧ ∀ i,(q i:ℝ)∈Icc a b
  · simpa only [if_pos hq] using measurable_continuousLuxPartition_psi
      (fun i=>(q i:ℝ)) m (fun i=>hm (q i) (hq.2 i))
  · simp only [if_neg hq]
    exact measurable_const

/-- Adaptedness receiver at each fixed real time, using only rational-time
measurability up to that time and actual continuous paths. -/
theorem measurable_intervalLux_psi (m : ℝ→Ω→H) (a b : ℝ)
    (hm : ∀ r : ℚ,(r:ℝ)∈Icc a b→Measurable (m r))
    (hc : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc a b)) :
    Measurable (fun ω=>intervalLux orliczPsi (fun t=>m t ω) a b) := by
  by_cases h : a<b
  · have H : (fun ω=>intervalLux orliczPsi (fun t=>m t ω) a b)=
        (fun ω=>rationalIntervalLux orliczPsi (fun t=>m t ω) a b) := funext (fun ω=>intervalLux_eq_rational _ h (hc ω))
    rw [H]
    exact measurable_rationalIntervalLux_psi m a b hm
  · have H : (fun ω=>intervalLux orliczPsi (fun t=>m t ω) a b)=(fun _ : Ω=>(0:ℝ≥0∞)) :=
      funext (fun ω=>intervalLux_eq_zero_of_le _ (le_of_not_gt h))
    rw [H]
    exact measurable_const

end Measurable
end
end R256.Actual
