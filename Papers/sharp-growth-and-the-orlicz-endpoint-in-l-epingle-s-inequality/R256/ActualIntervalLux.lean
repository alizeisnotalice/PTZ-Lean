import R256.ActualWindowBound
import R256.ActualGaugeGeometry

/-! Genuine continuous-time interval Luxemburg variation. The ordinary
partition supremum is used; non-strict clamped partitions needed for time
splitting are justified by continuous perturbation, not assumed equivalent. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H]

def intervalLux (Φ : ℝ→ℝ) (m : ℝ→H) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1)→ℝ, if StrictMono π ∧ ∀ i,π i∈Icc a b
    then continuousLuxPartition Φ m π else 0

theorem intervalLux_unit (Φ : ℝ→ℝ) (m : ℝ→H) :
    intervalLux Φ m 0 1=continuousLux Φ m := rfl

theorem intervalLux_mono (Φ : ℝ→ℝ) (m : ℝ→H) {a b c d : ℝ}
    (h : Icc a b⊆Icc c d) : intervalLux Φ m a b ≤ intervalLux Φ m c d := by
  unfold intervalLux
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with hπ
  · exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ.1,fun i=>h (hπ.2 i)⟩]))
  · exact bot_le

theorem actual_psi_monotone : MonotoneOn orliczPsi (Ici 0) := by
  rw [←psiAlpha_one_eq]
  exact monotoneOn_PsiAlpha (by norm_num)

theorem partition_modular_of_lux_lt (Φ : ℝ→ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℝ→H) {a b t : ℝ} (ht : 0<t) {n : ℕ} (π : Fin (n+1)→ℝ)
    (hπ : StrictMono π) (hmem : ∀ i,π i∈Icc a b)
    (h : intervalLux Φ m a b<ENNReal.ofReal t) :
    (∑ i : Fin n,Φ (‖m (π i.succ)-m (π i.castSucc)‖/t))≤1 := by
  have hP : continuousLuxPartition Φ m π ≤ intervalLux Φ m a b := by
    unfold intervalLux
    exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ,hmem⟩]))
  have ht' := hP.trans_lt h
  unfold continuousLuxPartition at ht'
  obtain ⟨v,⟨s,hs,hS,rfl⟩,hvs⟩ := sInf_lt_iff.mp ht'
  have hst := (ENNReal.ofReal_lt_ofReal_iff ht).mp hvs
  apply le_trans _ hS
  apply Finset.sum_le_sum
  intro i hi
  apply hΦ (by positivity : 0≤‖m (π i.succ)-m (π i.castSucc)‖/t)
    (by positivity : 0≤‖m (π i.succ)-m (π i.castSucc)‖/s)
  exact div_le_div_of_nonneg_left (norm_nonneg _) hs hst.le

theorem intervalLux_le_of_partitions_modular (Φ : ℝ→ℝ) (m : ℝ→H)
    {a b t : ℝ} (ht : 0<t)
    (h : ∀ n (π : Fin (n+1)→ℝ),StrictMono π→(∀ i,π i∈Icc a b) →
      (∑ i : Fin n,Φ (‖m (π i.succ)-m (π i.castSucc)‖/t))≤1) :
    intervalLux Φ m a b≤ENNReal.ofReal t := by
  unfold intervalLux
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with hπ
  · exact sInf_le ⟨t,ht,h n π hπ.1 hπ.2,rfl⟩
  · exact bot_le

/-- For continuous paths the modular test at a strictly larger Luxemburg
scale holds on arbitrary nondecreasing partitions, including repeated
clamped endpoints. -/
theorem psi_modular_nonstrict_of_intervalLux_lt (m : ℝ→H) {a b t : ℝ}
    (hm : ContinuousOn m (Icc a b)) (hab : a≤b) (ht : 0<t)
    {n : ℕ} (π : Fin (n+1)→ℝ) (hπ : Monotone π) (hmem : ∀ i,π i∈Icc a b)
    (h : intervalLux orliczPsi m a b<ENNReal.ofReal t) :
    (∑ i : Fin n,orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/t))≤1 := by
  rcases eq_or_lt_of_le hab with he | hab'
  · have hconst (i : Fin (n+1)) : π i=a := le_antisymm (he ▸ (hmem i).2) (hmem i).1
    simp [hconst]
  · let g := fun i : Fin (n+1)=>a+(b-a)*(i.val:ℝ)/(n+1)
    have hgmono : StrictMono g := by
      intro i j hij
      dsimp [g]
      have hi : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast hij
      exact add_lt_add_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hi (sub_pos.mpr hab')) (by positivity)) _
    have hgmem (i : Fin (n+1)) : g i∈Icc a b := by
      have hi : (i.val:ℝ)≤(n+1:ℝ) := by exact_mod_cast i.isLt.le
      constructor
      · show a≤a+(b-a)*(i.val:ℝ)/(n+1)
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) (by positivity))
      · show a+(b-a)*(i.val:ℝ)/(n+1)≤b
        rw [show a+(b-a)*(i.val:ℝ)/(n+1)=a+(b-a)*((i.val:ℝ)/(n+1)) by ring]
        have H := (div_le_one (by positivity : 0<(n+1:ℝ))).2 hi
        nlinarith [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hab)]
    let e : ℕ→ℝ := fun j=>1/(j+1:ℝ)
    have he0 (j : ℕ) : 0<e j := by dsimp [e]; positivity
    have he1 (j : ℕ) : e j≤1 := by dsimp [e]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    let p := fun j i=>(1-e j)*π i+e j*g i
    have hpm (j : ℕ) : StrictMono (p j) := by
      intro i l hil
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hπ hil.le) (sub_nonneg.mpr (he1 j)))
        (mul_lt_mul_of_pos_left (hgmono hil) (he0 j))
    have hpI (j : ℕ) (i : Fin (n+1)) : p j i∈Icc a b :=
      (convex_Icc a b) (hmem i) (hgmem i) (sub_nonneg.mpr (he1 j)) (he0 j).le
        (by ring : 1-e j+e j=1)
    have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim (i : Fin (n+1)) : Tendsto (fun j=>p j i) atTop (𝓝 (π i)) := by
      have H : Tendsto (fun j=> (1-e j)*π i+e j*g i) atTop (𝓝 ((1-0)*π i+0*g i)) :=
        ((tendsto_const_nhds.sub he).mul tendsto_const_nhds).add (he.mul tendsto_const_nhds)
      simpa [p] using H
    have hmlim (i : Fin (n+1)) : Tendsto (fun j=>m (p j i)) atTop (𝓝 (m (π i))) :=
      (hm _ (hmem i)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim i,Eventually.of_forall (fun j=>hpI j i)⟩)
    have hsum : Tendsto (fun j=>∑ i : Fin n,orliczPsi (‖m (p j i.succ)-m (p j i.castSucc)‖/t))
        atTop (𝓝 (∑ i : Fin n,orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/t))) := by
      apply tendsto_finset_sum
      intro i hi
      have hh := ((hmlim i.succ).sub (hmlim i.castSucc)).norm.div_const t
      exact (continuousOn_psi _ (show ‖m (π i.succ)-m (π i.castSucc)‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall (fun j=>(show ‖m (p j i.succ)-m (p j i.castSucc)‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le))⟩)
    apply le_of_tendsto hsum
    exact Eventually.of_forall (fun j=>partition_modular_of_lux_lt orliczPsi actual_psi_monotone
      m ht (p j) (hpm j) (hpI j) h)

/-- On each time interval the clamped increments decompose exactly into
the increments before and after the splitting time. -/
theorem clamped_increment_split (m : ℝ→H) (b s t : ℝ) (hst : s≤t) :
    m t-m s=(m (min t b)-m (min s b))+(m (max t b)-m (max s b)) := by
  rcases le_or_gt t b with ht|ht
  · rw [min_eq_left ht,min_eq_left (hst.trans ht),max_eq_right ht,max_eq_right (hst.trans ht)]
    simp
  · rcases le_or_gt b s with hs|hs
    · rw [min_eq_right (hs.trans hst),min_eq_right hs,max_eq_left (hs.trans hst),max_eq_left hs]
      simp
    · rw [min_eq_right ht.le,min_eq_left hs.le,max_eq_left ht.le,max_eq_right hs.le]
      abel

theorem intervalLux_subadditive (m : ℝ→H) {a b c : ℝ}
    (hab : a≤b) (hbc : b≤c) (hm : ContinuousOn m (Icc a c)) :
    intervalLux orliczPsi m a c ≤ intervalLux orliczPsi m a b+intervalLux orliczPsi m b c := by
  let U := intervalLux orliczPsi m a b
  let V := intervalLux orliczPsi m b c
  change intervalLux orliczPsi m a c≤U+V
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
  apply intervalLux_le_of_partitions_modular _ m (add_pos hx0 hy0)
  intro n π hπ hp
  let p := fun i=>min (π i) b
  let q := fun i=>max (π i) b
  have hpI (i : Fin (n+1)) : p i∈Icc a b := ⟨le_min (hp i).1 hab,min_le_right _ _⟩
  have hqI (i : Fin (n+1)) : q i∈Icc b c := ⟨le_max_right _ _,max_le (hp i).2 hbc⟩
  have hps : Icc a b⊆Icc a c := fun z hz=>⟨hz.1,hz.2.trans hbc⟩
  have hqs : Icc b c⊆Icc a c := fun z hz=>⟨hab.trans hz.1,hz.2⟩
  have hP := psi_modular_nonstrict_of_intervalLux_lt m (hm.mono hps) hab hx0 p
    (fun i j hij=>min_le_min_right _ (hπ.monotone hij)) hpI hx
  have hQ := psi_modular_nonstrict_of_intervalLux_lt m (hm.mono hqs) hbc hy0 q
    (fun i j hij=>max_le_max_right _ (hπ.monotone hij)) hqI hy
  let X := fun i : Fin n=>‖m (p i.succ)-m (p i.castSucc)‖
  let Y := fun i : Fin n=>‖m (q i.succ)-m (q i.castSucc)‖
  apply le_trans _ (psi_modular_triangle X Y (fun i=>norm_nonneg _) (fun i=>norm_nonneg _) hx0 hy0 hP hQ)
  apply Finset.sum_le_sum
  intro i hi
  apply actual_psi_monotone (show ‖m (π i.succ)-m (π i.castSucc)‖/(x+y)∈Ici 0 from div_nonneg (norm_nonneg _) (add_pos hx0 hy0).le)
    (show (X i+Y i)/(x+y)∈Ici 0 from div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_pos hx0 hy0).le)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [clamped_increment_split m b _ _ (hπ.monotone (Fin.castSucc_le_succ i))]
  exact norm_add_le _ _

end
end R256.Actual
