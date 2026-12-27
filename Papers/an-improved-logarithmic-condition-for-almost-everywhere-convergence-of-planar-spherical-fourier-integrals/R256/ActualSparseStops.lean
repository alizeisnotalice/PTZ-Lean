import R256.ActualSparsePath

/-! Genuine finite-horizon discrete sparse stopping rules, using the
actual path variation and the actual nonnegative maximal input process.
These rules are stopping times in the original filtration. The
conditional probability sparsity estimate from the weak bound is a
separate step. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

def sparseCrossing (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (s n : ℕ) : Prop :=
  0<F s ∧ (ENNReal.ofReal (K*F s)<discreteIntervalLux orliczPsi m s n ∨ K*F s<F n)

def sparseCandidates (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N s : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun n=>s<n ∧ sparseCrossing m F K s n)

def sparseNext (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N s : ℕ) : ℕ :=
  if h : (sparseCandidates m F K N s).Nonempty then (sparseCandidates m F K N s).min' h else N+1

theorem sparseNext_le_sentinel (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N s : ℕ) :
    sparseNext m F K N s≤N+1 := by
  unfold sparseNext
  split_ifs with h
  · have HH := Finset.min'_mem _ h
    have H := Finset.mem_range.mp (Finset.mem_filter.mp HH).1
    exact H.le
  · rfl

theorem sparseNext_gt_of_active (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) {N s : ℕ} (hs : s≤N) :
    s<sparseNext m F K N s := by
  unfold sparseNext
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
  · omega

theorem sparseNext_sentinel_fixed (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N : ℕ) :
    sparseNext m F K N (N+1)=N+1 := by
  have hn : ¬(sparseCandidates m F K N (N+1)).Nonempty := by
    rintro ⟨n,hn⟩
    have h := Finset.mem_filter.mp hn
    have hlt := Finset.mem_range.mp h.1
    omega
  simp [sparseNext,hn]

theorem sparseNext_le_iff {m : ℕ→H} {F : ℕ→ℝ} {K : ℝ} {N s r : ℕ} (hr : r≤N) :
    sparseNext m F K N s≤r ↔ ∃ n≤r,s<n ∧ n≤N ∧ sparseCrossing m F K s n := by
  unfold sparseNext
  split_ifs with h
  · constructor
    · intro hn
      have hmem := Finset.min'_mem _ h
      exact ⟨_,hn,(Finset.mem_filter.mp hmem).2.1,by have H:=Finset.mem_range.mp (Finset.mem_filter.mp hmem).1; omega,
        (Finset.mem_filter.mp hmem).2.2⟩
    · rintro ⟨n,hn,hs,hnN,hcross⟩
      exact (Finset.min'_le _ n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hs,hcross⟩)).trans hn
  · constructor
    · intro hn; omega
    · rintro ⟨n,hn,hs,hnN,hcross⟩
      exact False.elim (h ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hs,hcross⟩⟩)

def sparseStop (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N : ℕ) : ℕ→ℕ
  | 0 => 0
  | j+1 => sparseNext m F K N (sparseStop m F K N j)

theorem sparseStop_le_sentinel (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N j : ℕ) :
    sparseStop m F K N j≤N+1 := by
  cases j with
  | zero => simp [sparseStop]
  | succ j => exact sparseNext_le_sentinel _ _ _ _ _

theorem sparseStop_succ_gt_of_active (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N j : ℕ)
    (h : sparseStop m F K N j≤N) : sparseStop m F K N j<sparseStop m F K N (j+1) :=
  sparseNext_gt_of_active _ _ _ h

theorem sparseStop_ge_index (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N j : ℕ) (hj : j≤N+1) :
    j≤sparseStop m F K N j := by
  induction j with
  | zero => simp [sparseStop]
  | succ j ih =>
    have hprev := sparseStop_le_sentinel m F K N j
    by_cases h : sparseStop m F K N j≤N
    · exact (Nat.succ_le_succ (ih (by omega))).trans (sparseStop_succ_gt_of_active _ _ _ _ _ h)
    · have he : sparseStop m F K N j=N+1 := by omega
      change j+1≤sparseNext m F K N (sparseStop m F K N j)
      rw [he,sparseNext_sentinel_fixed]
      exact hj

theorem sparseStop_sentinel (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N : ℕ) :
    sparseStop m F K N (N+1)=N+1 :=
  le_antisymm (sparseStop_le_sentinel _ _ _ _ _) (sparseStop_ge_index _ _ _ _ _ le_rfl)

theorem discreteIntervalLux_zero_path (m : ℕ→H) {a b : ℕ}
    (h : ∀ n∈Icc a b,m n=0) : discreteIntervalLux orliczPsi m a b=0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  change discreteIntervalLux orliczPsi m a b≤(0:ℝ≥0∞)+ε
  rw [zero_add,←ENNReal.ofReal_coe_nnreal]
  apply discreteIntervalLux_le_of_modular _ m (by exact_mod_cast hε)
  intro n π hπ hmem
  simp [modular,increment,h (π _) (hmem _)]

/-- The true pre-crossing path and maximal value bounds, before the next
active node or sentinel. The zero event is explicitly restricted to the
zero-persistence property of a nonnegative conditional input process. -/
theorem sparse_next_prebound (m : ℕ→H) (F : ℕ→ℝ) (hF : ∀ n,0≤F n)
    (hMF : ∀ n,‖m n‖≤F n) {K : ℝ} (hK : 1≤K) {N s n : ℕ}
    (hzero : F s=0→∀ j∈Icc s N,F j=0)
    (hsn : s≤n) (hnN : n≤N) (hn : n<sparseNext m F K N s) :
    discreteIntervalLux orliczPsi m s n≤ENNReal.ofReal (K*F s) ∧ F n≤K*F s := by
  by_cases hz : F s=0
  · have hzM (j : ℕ) (hj : j∈Icc s n) : m j=0 := by
      have hh := hMF j
      rw [hzero hz j ⟨hj.1,hj.2.trans hnN⟩] at hh
      exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    simp [discreteIntervalLux_zero_path m hzM,hz,hzero hz n ⟨hsn,hnN⟩]
  · have hFs : 0<F s := lt_of_le_of_ne (hF s) (Ne.symm hz)
    rcases eq_or_lt_of_le hsn with rfl|hsn'
    · rw [discreteIntervalLux_same]
      exact ⟨bot_le,by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (hF s)]⟩
    · have hnC : ¬sparseCrossing m F K s n := fun H=>
        (not_le_of_gt hn) ((sparseNext_le_iff hnN).2 ⟨n,le_rfl,hsn',hnN,H⟩)
      have H : ¬(ENNReal.ofReal (K*F s)<discreteIntervalLux orliczPsi m s n ∨ K*F s<F n) :=
        fun h=>hnC ⟨hFs,h⟩
      exact ⟨le_of_not_gt (fun h=>H (Or.inl h)),le_of_not_gt (fun h=>H (Or.inr h))⟩

section Stopping
variable {Ω : Type*} {mspace : MeasurableSpace Ω}
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The actual finite-horizon variation uses no information after the last
partition time. -/
theorem discreteIntervalLux_measurable_at (f : Filtration ℕ mspace) (m : ℕ→Ω→H)
    (hM : ∀ n,Measurable[f n] (m n)) {a b r : ℕ} (hb : b≤r) :
    Measurable[f r] (fun ω=>discreteIntervalLux orliczPsi (fun t=>m t ω) a b) := by
  letI : MeasurableSpace Ω := f r
  unfold discreteIntervalLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π ∧ ∀ i,π i∈Icc a b
  · let g := fun j=>m (min j r)
    have hg (j : ℕ) : Measurable (g j) := (hM _).mono (f.mono (min_le_right _ _)) le_rfl
    have he (ω : Ω) : luxPartition orliczPsi (fun j=>m j ω) π=luxPartition orliczPsi (fun j=>g j ω) π := by
      have hmin (i : Fin (n+1)) : min (π i) r=π i := min_eq_left ((hπ.2 i).2.trans hb)
      simp [luxPartition,modular,increment,g,hmin]
    simp only [if_pos hπ]
    simp_rw [he,←psiAlpha_one_eq]
    exact measurable_luxPartition_PsiAlpha (α:=1) (by norm_num) g π hg
  · simp only [if_neg hπ]
    exact measurable_const

theorem sparseCrossing_measurable_at (f : Filtration ℕ mspace) (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hM : ∀ n,Measurable[f n] (m n)) (hF : ∀ n,Measurable[f n] (F n))
    (K : ℝ) {s n r : ℕ} (hs : s≤r) (hn : n≤r) :
    MeasurableSet[f r] {ω | sparseCrossing (fun t=>m t ω) (fun t=>F t ω) K s n} := by
  letI : MeasurableSpace Ω := f r
  have hFs : Measurable (F s) := (hF s).mono (f.mono hs) le_rfl
  have hFn : Measurable (F n) := (hF n).mono (f.mono hn) le_rfl
  have hV := discreteIntervalLux_measurable_at f m hM (a:=s) hn
  have hK : Measurable (fun ω=>K*F s ω) := measurable_const.mul hFs
  exact (measurableSet_lt measurable_const hFs).inter
    ((measurableSet_lt hK.ennreal_ofReal hV).union (measurableSet_lt hK hFn))

/-- Actual next-stop measurability from the previous genuine stopping
rule, not from a pre-assumed future sparsity event. -/
theorem sparseNext_isStoppingTime (f : Filtration ℕ mspace) (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hM : ∀ n,Measurable[f n] (m n)) (hF : ∀ n,Measurable[f n] (F n))
    (K : ℝ) (N : ℕ) (σ : Ω→ℕ) (hσ : IsStoppingTime f σ) :
    IsStoppingTime f (fun ω=>sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)) := by
  intro r
  letI : MeasurableSpace Ω := f r
  by_cases hr : r≤N
  · have he : {ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)≤r}=
      ⋃ s : Fin (r+1),⋃ n : Fin (r+1),{ω | σ ω=s.val}∩
        {ω | s.val<n.val ∧ n.val≤N ∧ sparseCrossing (fun t=>m t ω) (fun t=>F t ω) K s.val n.val} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      rw [sparseNext_le_iff hr]
      constructor
      · rintro ⟨n,hn,hs,hnN,hc⟩
        exact ⟨⟨σ ω,by omega⟩,⟨n,by omega⟩,rfl,hs,hnN,hc⟩
      · rintro ⟨s,n,he,hs,hnN,hc⟩
        exact ⟨n,Nat.le_of_lt_succ n.isLt,he.symm ▸ hs,hnN,he.symm ▸ hc⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro s
    apply MeasurableSet.iUnion
    intro n
    have hs : MeasurableSet {ω | σ ω=s.val} :=
      (f.mono (Nat.le_of_lt_succ s.isLt)) _ (hσ.measurableSet_eq_of_countable s.val)
    have hC := sparseCrossing_measurable_at f m F hM hF K (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ n.isLt)
    by_cases H : s.val<n.val ∧ n.val≤N
    · simpa only [H.1,H.2,true_and] using hs.inter hC
    · have hE : {ω | s.val<n.val ∧ n.val≤N ∧ sparseCrossing (fun t=>m t ω) (fun t=>F t ω) K s.val n.val}=∅ := by
        ext ω
        simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        exact fun h=>H ⟨h.1,h.2.1⟩
      rw [hE,inter_empty]
      exact MeasurableSet.empty
  · have he : {ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)≤r}=univ := by
      ext ω
      simp only [mem_setOf_eq,mem_univ,iff_true]
      exact (sparseNext_le_sentinel _ _ _ _ _).trans (by omega)
    rw [he]
    exact MeasurableSet.univ

theorem sparseStop_isStoppingTime (f : Filtration ℕ mspace) (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hM : ∀ n,Measurable[f n] (m n)) (hF : ∀ n,Measurable[f n] (F n))
    (K : ℝ) (N j : ℕ) :
    IsStoppingTime f (fun ω=>sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j) := by
  induction j with
  | zero => exact isStoppingTime_const _ _
  | succ j ih => exact sparseNext_isStoppingTime f m F hM hF K N _ ih

end Stopping
end
end R256.Actual
