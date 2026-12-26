import GridSqrt.CoordinateGeometry
import GridSqrt.Spacing

/-! Actual fixed-spacing single-coordinate measure calculation.
The one-dimensional strips are measured with real Lebesgue volume;
the finite label average and mixed spacing Fubini are the next step.
Draft; no compiler result claimed. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Set Real Finset
open scoped ENNReal BigOperators

def leftWindow (d b c : ℝ) : Set ℝ := Set.Icc (-b/2) (c/2-d)

theorem leftWindow_length (d b c : ℝ) :
    volume.real (leftWindow d b c)=max 0 ((b+c)/2-d) := by
  unfold leftWindow
  rw [Measure.real,Real.volume_Icc,show c/2-d-(-b/2)=(b+c)/2-d by ring]
  by_cases h : 0≤(b+c)/2-d
  · rw [ENNReal.toReal_ofReal h,max_eq_right h]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),ENNReal.toReal_zero,
      max_eq_left (le_of_not_ge h)]

theorem leftWindow_subset {d b c : ℝ} (hb : 0≤b) (hbc : b≤c) (hc : c<2*d) :
    leftWindow d b b ⊆ leftWindow d b c ∧
      leftWindow d b c⊆Set.Icc (-b/2) (b/2) := by
  constructor <;> intro u hu <;> exact ⟨hu.1,by linarith [hu.2]⟩

theorem windows_disjoint {d b c : ℝ} (hc : c<2*d) :
    Disjoint (rightWindow d b c) (leftWindow d b c) := by
  rw [Set.disjoint_left]
  intro u hR hL
  linarith [hR.1,hL.2]

theorem leftWindow_difference_length {d b c : ℝ} (hb : 0≤b) (hbc : b≤c)
    (hc : c<2*d) :
    volume.real (leftWindow d b c \ leftWindow d b b)=
      max 0 ((b+c)/2-d)-max 0 (b-d) := by
  have hh := (leftWindow_subset hb hbc hc).1
  rw [measureReal_sdiff hh (by unfold leftWindow;exact measurableSet_Icc)
      (by unfold leftWindow; exact measure_Icc_lt_top.ne),
      leftWindow_length,leftWindow_length]
  rw [show (b+b)/2-d=b-d by ring]

theorem capture_measurable {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    {d b x : Ω→ℝ} (hd : Measurable d) (hb : Measurable b) (hx : Measurable x) :
    Measurable (fun ω=>capture m (d ω) (b ω) (x ω)) := by
  have he : (fun ω=>capture m (d ω) (b ω) (x ω)) =
      (fun ω=>∑ k : Fin m, if (k.val:ℝ)*d ω∈Set.Icc (x ω-b ω/2) (x ω+b ω/2)
        then (1:ℕ) else 0) := by
    funext ω
    unfold capture sites
    rw [←Finset.sum_filter,Finset.sum_const]
    simp
  rw [he]
  apply Finset.measurable_sum
  intro k _
  have h₁ : Measurable (fun ω=>(k.val:ℝ)*d ω) := measurable_const.mul hd
  exact Measurable.ite (measurableSet_le (hx.sub (hb.div_const 2)) h₁ |>.inter
    (measurableSet_le h₁ (hx.add (hb.div_const 2)))) measurable_const measurable_const

def doubleSection {m : ℕ} (d b : ℝ) (k : Fin m) : Set ℝ :=
  {u | capture m d b (sampleCenter d k u)=2}
def transitionSection {m : ℕ} (d b c : ℝ) (k : Fin m) : Set ℝ :=
  {u | capture m d b (sampleCenter d k u)=1 ∧
    capture m d c (sampleCenter d k u)=2}

theorem doubleSection_measurable {m : ℕ} (d b : ℝ) (k : Fin m) :
    MeasurableSet (doubleSection d b k) := by
  unfold doubleSection
  exact (capture_measurable m measurable_const measurable_const
    (show Measurable (sampleCenter d k) from by unfold sampleCenter;fun_prop))
    (measurableSet_singleton 2)

theorem transitionSection_measurable {m : ℕ} (d b c : ℝ) (k : Fin m) :
    MeasurableSet (transitionSection d b c k) := by
  unfold transitionSection
  have hm : Measurable (sampleCenter d k) := by unfold sampleCenter;fun_prop
  exact ((capture_measurable m measurable_const measurable_const hm)
    (measurableSet_singleton 1)).inter
    ((capture_measurable m measurable_const measurable_const hm)
      (measurableSet_singleton 2))

theorem noiseLaw_real {b : ℝ} (hb : 0<b) {E : Set ℝ} (hE : MeasurableSet E) :
    (noiseLaw b).real E = volume.real (E∩Set.Icc (-b/2) (b/2))/b := by
  unfold noiseLaw
  rw [Measure.real,Measure.smul_apply,Measure.restrict_apply hE,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hb.le)]
  unfold Measure.real
  simp only [div_eq_mul_inv]
  exact mul_comm _ _

/-- Exact window descriptions after restricting to the true noise support. -/
theorem doubleSection_window {m : ℕ} {d b : ℝ} (hd : 0<d) (hb : 0<b)
    (hb2 : b<2*d) (k : Fin m) :
    doubleSection d b k∩Set.Icc (-b/2) (b/2) =
      (if k.val+1<m then rightWindow d b b else ∅) ∪
      (if 0<k.val then leftWindow d b b else ∅) := by
  ext u
  constructor
  · rintro ⟨hu,hW⟩
    rcases (sample_double_iff hd hb2 hW).mp hu with hR|hL
    · exact Or.inl (by rw [if_pos hR.1];exact ⟨hR.2,hW.2⟩)
    · exact Or.inr (by rw [if_pos hL.1];exact ⟨hW.1,hL.2⟩)
  · intro hu
    have hW : u∈Set.Icc (-b/2) (b/2) := by
      rcases hu with hr|hl
      · split_ifs at hr with h
        · exact (rightWindow_subset hb.le le_rfl hb2).2 hr
        · exact hr.elim
      · split_ifs at hl with h
        · exact (leftWindow_subset hb.le le_rfl hb2).2 hl
        · exact hl.elim
    refine ⟨(sample_double_iff hd hb2 hW).mpr ?_,hW⟩
    rcases hu with hr|hl
    · split_ifs at hr with h
      · exact Or.inl ⟨h,hr.1⟩
      · exact hr.elim
    · split_ifs at hl with h
      · exact Or.inr ⟨h,hl.2⟩
      · exact hl.elim

theorem transitionSection_window {m : ℕ} {d b c : ℝ} (hd : 0<d) (hb : 0<b)
    (hbc : b≤c) (hc : c<2*d) (k : Fin m) :
    transitionSection d b c k∩Set.Icc (-b/2) (b/2) =
      (if k.val+1<m then rightWindow d b c \ rightWindow d b b else ∅) ∪
      (if 0<k.val then leftWindow d b c \ leftWindow d b b else ∅) := by
  ext u
  constructor
  · rintro ⟨hu,hW⟩
    rcases (sample_transition_iff hd hbc hc hW).mp hu with hR|hL
    · refine Or.inl ?_
      rw [if_pos hR.1]
      exact ⟨⟨hR.2.1,hW.2⟩,fun hh=>not_le_of_gt hR.2.2 hh.1⟩
    · refine Or.inr ?_
      rw [if_pos hL.1]
      exact ⟨⟨hW.1,hL.2.2⟩,fun hh=>not_le_of_gt hL.2.1 hh.2⟩
  · intro hu
    have hW : u∈Set.Icc (-b/2) (b/2) := by
      rcases hu with hr|hl
      · split_ifs at hr with h
        · exact (rightWindow_subset hb.le hbc hc).2 hr.1
        · exact hr.elim
      · split_ifs at hl with h
        · exact (leftWindow_subset hb.le hbc hc).2 hl.1
        · exact hl.elim
    refine ⟨(sample_transition_iff hd hbc hc hW).mpr ?_,hW⟩
    rcases hu with hr|hl
    · split_ifs at hr with h
      · exact Or.inl ⟨h,hr.1.1,lt_of_not_ge (fun hh=>hr.2 ⟨hh,hW.2⟩)⟩
      · exact hr.elim
    · split_ifs at hl with h
      · exact Or.inr ⟨h,lt_of_not_ge (fun hh=>hl.2 ⟨hW.1,hh⟩),hl.1.2⟩
      · exact hl.elim

/-- Local volume receiver for left/right windows and their difference
subsets. This applies independently of label boundary cases. -/
private theorem disjoint_conditioned_windows_real {d b c : ℝ} (hc : c<2*d)
    (R L : Set ℝ) (hR : R⊆rightWindow d b c) (hL : L⊆leftWindow d b c)
    (hLm : MeasurableSet L) (p q : Prop) [Decidable p] [Decidable q] :
    volume.real ((if p then R else ∅) ∪ (if q then L else ∅))=
      (if p then volume.real R else 0)+(if q then volume.real L else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  have hdis := (windows_disjoint hc).mono hR hL
  have hfR : volume R≠∞ :=
    measure_ne_top_of_subset hR (by unfold rightWindow;exact measure_Icc_lt_top.ne)
  have hfL : volume L≠∞ :=
    measure_ne_top_of_subset hL (by unfold leftWindow;exact measure_Icc_lt_top.ne)
  unfold Measure.real
  rw [measure_union hdis hLm,ENNReal.toReal_add hfR hfL]

theorem fixed_label_double_probability {m : ℕ} {d b : ℝ}
    (hd : 0<d) (hb : 0<b) (hb2 : b<2*d) (k : Fin m) :
    (noiseLaw b).real (doubleSection d b k) =
      ((if k.val+1<m then (1:ℝ) else 0)+(if 0<k.val then 1 else 0))
        *max 0 (b-d)/b := by
  rw [noiseLaw_real hb (doubleSection_measurable _ _ _),doubleSection_window hd hb hb2]
  rw [disjoint_conditioned_windows_real hb2 _ _ Subset.rfl Subset.rfl
      (by unfold leftWindow;exact measurableSet_Icc),
      rightWindow_length,leftWindow_length,show (b+b)/2-d=b-d by ring]
  split_ifs <;> ring

theorem fixed_label_transition_probability {m : ℕ} {d b c : ℝ}
    (hd : 0<d) (hb : 0<b) (hbc : b≤c) (hc : c<2*d) (k : Fin m) :
    (noiseLaw b).real (transitionSection d b c k) =
      ((if k.val+1<m then (1:ℝ) else 0)+(if 0<k.val then 1 else 0))
        *(max 0 ((b+c)/2-d)-max 0 (b-d))/b := by
  rw [noiseLaw_real hb (transitionSection_measurable _ _ _ _),
    transitionSection_window hd hb hbc hc]
  rw [disjoint_conditioned_windows_real hc _ _ sdiff_subset sdiff_subset
      (by unfold leftWindow;exact measurableSet_Icc.diff measurableSet_Icc),
      rightWindow_difference_length hb.le hbc hc,
      leftWindow_difference_length hb.le hbc hc]
  split_ifs <;> ring

def sampleLaw (m : ℕ) (b : ℝ) : Measure (Fin m×ℝ) :=
  (siteLaw m).prod (noiseLaw b)

/-- True Fubini against the uniform finite site law. -/
theorem sampleLaw_real_sum {m : ℕ} {b : ℝ} (hm : 0<m) (hb : 0<b)
    {E : Set (Fin m×ℝ)} (hE : MeasurableSet E) :
    (sampleLaw m b).real E =
      (1/(m:ℝ))*∑ k : Fin m,(noiseLaw b).real ((fun u=>(k,u)) ⁻¹' E) := by
  classical
  letI : IsProbabilityMeasure (noiseLaw b) := ⟨noise_mass hb⟩
  letI : IsProbabilityMeasure (siteLaw m) := ⟨site_mass hm⟩
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  unfold sampleLaw Measure.real
  rw [Measure.prod_apply hE,siteLaw,lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  rw [ENNReal.toReal_sum (by finiteness)]
  simp_rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hmr.le),one_div]
  rw [Finset.mul_sum]

theorem measurable_sampleCenter_pair {m : ℕ} (d : ℝ) :
    Measurable (fun z : Fin m×ℝ=>sampleCenter d z.1 z.2) := by
  unfold sampleCenter
  have h : Measurable (fun k : Fin m=>(k.val:ℝ)) := measurable_of_finite _
  exact ((h.comp measurable_fst).mul_const _).add measurable_snd

theorem right_label_sum {m : ℕ} (hm : 0<m) :
    (∑ k : Fin m,if k.val+1<m then (1:ℝ) else 0)=(m-1:ℕ) := by
  classical
  have h (k : Fin m) : k.val+1<m↔k.val<m-1 := by omega
  simp_rw [h]
  rw [←Finset.sum_filter,Finset.sum_const,Fin.card_filter_val_lt,min_eq_right (by omega)]
  simp

theorem left_label_sum {m : ℕ} (hm : 0<m) :
    (∑ k : Fin m,if 0<k.val then (1:ℝ) else 0)=(m-1:ℕ) := by
  classical
  have h (k : Fin m) : 0<k.val↔¬k.val<1 := by omega
  simp_rw [h,←Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  have hh := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (Fin m))) (fun k=>k.val<1)
  rw [Fin.card_filter_val_lt,min_eq_right hm,Finset.card_univ,Fintype.card_fin] at hh
  congr 1
  omega

def pairDouble {m : ℕ} (d b : ℝ) : Set (Fin m×ℝ) :=
  {z | capture m d b (sampleCenter d z.1 z.2)=2}
def pairTransition {m : ℕ} (d b c : ℝ) : Set (Fin m×ℝ) :=
  {z | capture m d b (sampleCenter d z.1 z.2)=1 ∧
    capture m d c (sampleCenter d z.1 z.2)=2}

theorem fixed_spacing_double_probability {m : ℕ} (hm : 4≤m) {d b : ℝ}
    (hd : 0<d) (hb : 0<b) (hb2 : b<2*d) :
    (sampleLaw m b).real (pairDouble (m:=m) d b) =
      2*a m*max (b-d) 0 / b := by
  have hm0 : 0<m := by omega
  have hmr : (0:ℝ)<m := by exact_mod_cast hm0
  have hE : MeasurableSet (pairDouble (m:=m) d b) := by
    unfold pairDouble
    exact (capture_measurable m measurable_const measurable_const
      (measurable_sampleCenter_pair d)) (measurableSet_singleton 2)
  rw [sampleLaw_real_sum hm0 hb hE]
  have hsec (k : Fin m) : (fun u=>(k,u)) ⁻¹' pairDouble d b=doubleSection d b k := rfl
  simp_rw [hsec,fixed_label_double_probability hd hb hb2]
  simp_rw [add_mul,add_div]
  rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_div,
    ←Finset.sum_mul,←Finset.sum_mul,right_label_sum hm0,left_label_sum hm0]
  rw [Nat.cast_sub (show 1≤m by omega)]
  unfold a
  rw [max_comm (0:ℝ)]
  field_simp [hmr.ne',hb.ne']
  ring

theorem fixed_spacing_transition_probability {m : ℕ} (hm : 4≤m) {d b c : ℝ}
    (hd : 0<d) (hb : 0<b) (hbc : b≤c) (hc : c<2*d) :
    (sampleLaw m b).real (pairTransition (m:=m) d b c) =
      2*a m*(max ((b+c)/2-d) 0-max (b-d) 0)/b := by
  have hm0 : 0<m := by omega
  have hmr : (0:ℝ)<m := by exact_mod_cast hm0
  have hE : MeasurableSet (pairTransition (m:=m) d b c) := by
    unfold pairTransition
    exact ((capture_measurable m measurable_const measurable_const
      (measurable_sampleCenter_pair d)) (measurableSet_singleton 1)).inter
      ((capture_measurable m measurable_const measurable_const
      (measurable_sampleCenter_pair d)) (measurableSet_singleton 2))
  rw [sampleLaw_real_sum hm0 hb hE]
  have hsec (k : Fin m) : (fun u=>(k,u)) ⁻¹' pairTransition d b c=transitionSection d b c k := rfl
  simp_rw [hsec,fixed_label_transition_probability hd hb hbc hc,add_mul,add_div]
  rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_div,
    ←Finset.sum_mul,←Finset.sum_mul,right_label_sum hm0,left_label_sum hm0]
  rw [Nat.cast_sub (show 1≤m by omega)]
  unfold a
  simp_rw [max_comm (0:ℝ)]
  field_simp [hmr.ne',hb.ne']
  ring

end GridSqrt
