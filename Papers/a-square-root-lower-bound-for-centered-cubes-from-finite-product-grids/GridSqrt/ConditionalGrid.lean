import GridSqrt.ProductEvents

/-! Actual conditional law at the sampled grid side, including literal
binomial counts of all newly double coordinates. Draft source only. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory ProbabilityTheory Set Finset Real Filter
open scoped ENNReal BigOperators

def oldDouble (m : ℕ) (p : ℝ) : Set (CoordRaw m) :=
  {w | rawCapture ((2:ℝ)^p) w=2}

theorem oldDouble_measurable (m : ℕ) (p : ℝ) :
    MeasurableSet (oldDouble m p) :=
  (rawCapture_measurable m ((2:ℝ)^p)) (measurableSet_singleton _)

theorem noise_ae_support {b : ℝ} :
    ∀ᵐ x ∂noiseLaw b,x∈Icc (-b/2) (b/2) := by
  unfold noiseLaw
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem coord_ae_support {m : ℕ} (hm : 4≤m) (b : ℝ) (hb : 0<b) :
    ∀ᵐ w ∂coordLaw m b,w.1∈Icc 0 (P m) ∧ w.2.2∈Icc (-b/2) (b/2) := by
  letI : IsProbabilityMeasure (siteLaw m) := ⟨site_mass (by omega)⟩
  letI : IsProbabilityMeasure (noiseLaw b) := ⟨noise_mass hb⟩
  letI := spacing_probability hm
  unfold coordLaw
  have hM : MeasurableSet {w : CoordRaw m |
      w.1∈Icc 0 (P m) ∧ w.2.2∈Icc (-b/2) (b/2)} :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) measurableSet_Icc)
  rw [Measure.ae_prod_iff_ae_ae hM]
  filter_upwards [spacing_ae_support hm] with s hs
  have hM' : MeasurableSet {w : Fin m×ℝ | w.2∈Icc (-b/2) (b/2)} :=
    measurable_snd measurableSet_Icc
  have hN : ∀ᵐ w ∂(siteLaw m).prod (noiseLaw b),w.2∈Icc (-b/2) (b/2) :=
    (Measure.ae_prod_iff_ae_ae hM').2 (Eventually.of_forall fun _=>noise_ae_support)
  exact hN.mono (fun w hw=>⟨hs,hw⟩)

theorem raw_capture_one_or_two {m : ℕ} (hm : 4≤m) {p : ℝ}
    (hp : 0≤p) (hpP : p≤P m) :
    ∀ᵐ w ∂coordLaw m ((2:ℝ)^p),rawCapture ((2:ℝ)^p) w=1 ∨
      rawCapture ((2:ℝ)^p) w=2 := by
  have hb : 0<(2:ℝ)^p := by positivity
  filter_upwards [coord_ae_support hm ((2:ℝ)^p) hb] with w hw
  have hd : 1≤rawSpacing w := powTwo_one_le hw.1.1
  have hb2 := powTwo_lt_two hm hpP
  have hcap := capture_le_two (m:=m) (d:=rawSpacing w)
    (b:=(2:ℝ)^p) (x:=rawCenter w) (by linarith)
      (show (2:ℝ)^p<2*rawSpacing w by linarith)
  have hsite : w.2.1∈sites m (rawSpacing w) ((2:ℝ)^p) (rawCenter w) :=
    sample_site_mem hw.2
  have hnon := Finset.card_pos.mpr ⟨w.2.1,hsite⟩
  change 0 < rawCapture ((2:ℝ)^p) w at hnon
  change rawCapture ((2:ℝ)^p) w ≤ 2 at hcap
  omega

theorem oldDouble_real {m : ℕ} (hm : 4≤m) {p : ℝ}
    (hp : 0≤p) (hpP : p≤P m) :
    (coordLaw m ((2:ℝ)^p)).real (oldDouble m p)=p :=
  raw_double_probability hm hp hpP

theorem oldSingle_real {m : ℕ} (hm : 4≤m) {p : ℝ}
    (hp : 0≤p) (hpP : p≤P m) :
    (coordLaw m ((2:ℝ)^p)).real (oldDouble m p)ᶜ=1-p := by
  letI := coordLaw_probability hm (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p)
  rw [measureReal_compl (oldDouble_measurable _ _),oldDouble_real hm hp hpP,probReal_univ]

/-- All levels through the sample horizon use the same coordinate.
Conditioning its original double indicator to be false yields the exact
future-double probability from the public transition formula. -/
theorem conditional_single_future {m : ℕ} (hm : 4≤m) {p u : ℝ}
    (hp : 0≤p) (hu : 0≤u) (hpu : p+u≤P m) :
    (cond (coordLaw m ((2:ℝ)^p)) (oldDouble m p)ᶜ).real (oldDouble m (p+u)) =
      F p u/(1-p) := by
  let μ := coordLaw m ((2:ℝ)^p)
  have hpP := (le_add_of_nonneg_right hu).trans hpu
  letI : IsProbabilityMeasure μ :=
    coordLaw_probability hm (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p)
  have hEq : (oldDouble m p)ᶜ∩oldDouble m (p+u) =ᵐ[μ] transitionEvent m p u := by
    filter_upwards [raw_capture_one_or_two hm hp hpP] with w hw
    change ((¬rawCapture ((2:ℝ)^p) w=2) ∧
        rawCapture ((2:ℝ)^(p+u)) w=2) ↔
      (rawCapture ((2:ℝ)^p) w=1 ∧ rawCapture ((2:ℝ)^(p+u)) w=2)
    rcases hw with h|h <;> simp [h]
  change (cond μ (oldDouble m p)ᶜ).real _ = _
  rw [Measure.real, cond_apply (oldDouble_measurable _ _).compl,
    ENNReal.toReal_mul,ENNReal.toReal_inv,←Measure.real,←Measure.real,
    measureReal_congr hEq,raw_transition_probability hm hp hu hpu,
    oldSingle_real hm hp hpP]
  ring

def pAt (n j : ℕ) : ℝ := (j:ℝ)/(n:ℝ)

theorem pAt_nonneg (n j : ℕ) : 0≤pAt n j := by unfold pAt; positivity

theorem pAt_add (n j h : ℕ) : pAt n (j+h)=pAt n j+pAt n h := by
  unfold pAt; push_cast; ring

theorem pAt_le_P {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) : pAt n j≤P m := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hP0 : 0≤(n:ℝ)*P m := mul_nonneg hn'.le (P_pos hm).le
  unfold pAt
  apply (div_le_iff₀ hn').mpr
  exact (show (j:ℝ)≤(lastScale n m:ℝ) by exact_mod_cast hj).trans
    (by unfold lastScale;simpa [mul_comm] using Nat.floor_le hP0)


/-- Actual joint law is a probability on all n coordinates. -/
theorem jointLaw_probability {n m j : ℕ} (hm : 4≤m) :
    IsProbabilityMeasure (jointLaw n m j) := by
  letI : ∀ i : Fin n,IsProbabilityMeasure (coordLaw m (side n j)) :=
    fun _=>coordLaw_probability hm (side_pos n j)
  unfold jointLaw
  infer_instance

theorem doubleCoords_eq_pattern {n m j : ℕ} (w : RawGrid n m) :
    doubleCoords j w=occurrencePattern Finset.univ (fun _ : Fin n=>oldDouble m (pAt n j)) w := by
  apply Finset.ext
  intro i
  unfold doubleCoords occurrencePattern
  constructor
  · intro hi
    obtain ⟨hi,hcap⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    exact ⟨hi,hcap⟩
  · intro hi
    obtain ⟨hi,hcap⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    exact ⟨hi,hcap⟩

theorem double_count_binomial {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) (k : ℕ) :
    (jointLaw n m j).real {w | doubleCount j w=k}=
      (n.choose k:ℝ)*(pAt n j)^k*(1-pAt n j)^(n-k) := by
  let μ : Fin n→Measure (CoordRaw m) := fun _=>coordLaw m (side n j)
  letI : ∀ i : Fin n,IsProbabilityMeasure (μ i) :=
    fun _=>coordLaw_probability hm (side_pos n j)
  have he := @occurrenceCount_real (Fin n) inferInstance (fun _=>CoordRaw m)
    (fun _=>inferInstance) μ (fun _=>coordLaw_probability hm (side_pos n j))
    Finset.univ (fun _=>oldDouble m (pAt n j)) (fun _=>oldDouble_measurable _ _)
    (pAt n j) (fun _ _=> oldDouble_real hm (pAt_nonneg _ _) (pAt_le_P hn hm hj)) k
  simpa [doubleCount,doubleCoords_eq_pattern,occurrenceCount,jointLaw,
    μ,Finset.card_univ,Fintype.card_fin] using he

def conditionedFactor (n m j : ℕ) (D : Finset (Fin n)) (i : Fin n) :
    Measure (CoordRaw m) :=
  cond (coordLaw m (side n j)) (if i∈D then oldDouble m (pAt n j)
    else (oldDouble m (pAt n j))ᶜ)

theorem conditionedFactor_probability {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j ≤ lastScale n m) (hp : 0<pAt n j) (D : Finset (Fin n)) (i : Fin n) :
    IsProbabilityMeasure (conditionedFactor n m j D i) := by
  let μ := coordLaw m (side n j)
  letI : IsProbabilityMeasure μ := coordLaw_probability hm (side_pos _ _)
  have hpP := pAt_le_P hn hm hj
  have hp1 := hpP.trans_lt (P_lt_one hm)
  unfold conditionedFactor
  apply cond_isProbabilityMeasure
  by_cases hi : i∈D
  · rw [if_pos hi]
    have he := oldDouble_real hm hp.le hpP
    change μ.real _ = _ at he
    intro h
    rw [Measure.real,h,ENNReal.toReal_zero] at he
    linarith
  · rw [if_neg hi]
    have he := oldSingle_real hm hp.le hpP
    change μ.real _ = _ at he
    intro h
    rw [Measure.real,h,ENNReal.toReal_zero] at he
    linarith

theorem conditioned_grid_product {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j ≤ lastScale n m) (hp : 0<pAt n j) (D : Finset (Fin n)) :
    conditionedLaw n m j D=Measure.pi (conditionedFactor n m j D) := by
  let μ : Fin n→Measure (CoordRaw m) := fun _=>coordLaw m (side n j)
  letI : ∀ i : Fin n,IsProbabilityMeasure (μ i) :=
    fun _=>coordLaw_probability hm (side_pos n j)
  let A (i : Fin n) := if i∈D then oldDouble m (pAt n j)
    else (oldDouble m (pAt n j))ᶜ
  have hA (i : Fin n) : MeasurableSet (A i) := by
    unfold A
    split <;> first | exact oldDouble_measurable _ _ | exact (oldDouble_measurable _ _).compl
  have hA0 (i : Fin n) : μ i (A i)≠0 := by
    have hpP := pAt_le_P hn hm hj
    have hp1 := hpP.trans_lt (P_lt_one hm)
    unfold A
    by_cases hi : i∈D
    · rw [if_pos hi]
      have he := oldDouble_real hm hp.le hpP
      change (μ i).real _ = _ at he
      intro h
      rw [Measure.real,h,ENNReal.toReal_zero] at he
      linarith
    · rw [if_neg hi]
      have he := oldSingle_real hm hp.le hpP
      change (μ i).real _ = _ at he
      intro h
      rw [Measure.real,h,ENNReal.toReal_zero] at he
      linarith
  have he : {w : RawGrid n m | doubleCoords j w=D}=Set.univ.pi A := by
    simp_rw [doubleCoords_eq_pattern]
    change exactPattern Finset.univ D (fun _ : Fin n=>oldDouble m (pAt n j))=_
    rw [exactPattern_eq (Finset.subset_univ D)]
    congr 1
    funext i
    simp [patternRectangle,A]
  unfold conditionedLaw
  rw [he]
  exact @conditional_pi_rectangle (Fin n) inferInstance (fun _=>CoordRaw m)
    (fun _=>inferInstance) μ (fun _=>coordLaw_probability hm (side_pos n j)) A hA hA0

theorem conditioned_grid_probability {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) (hp : 0<pAt n j) (D : Finset (Fin n)) :
    IsProbabilityMeasure (conditionedLaw n m j D) := by
  letI (i : Fin n) := conditionedFactor_probability hn hm hj hp D i
  rw [conditioned_grid_product hn hm hj hp D]
  infer_instance

theorem conditioned_pattern_ae {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) (hp : 0<pAt n j) (D : Finset (Fin n)) :
    ∀ᵐ w ∂conditionedLaw n m j D,doubleCoords j w=D := by
  letI : ∀ i : Fin n,IsProbabilityMeasure (coordLaw m (side n j)) :=
    fun _=>coordLaw_probability hm (side_pos n j)
  letI : IsProbabilityMeasure (jointLaw n m j) := jointLaw_probability hm
  letI : IsProbabilityMeasure (conditionedLaw n m j D) :=
    conditioned_grid_probability hn hm hj hp D
  let E : Set (RawGrid n m) := {w | doubleCoords j w=D}
  have hE : MeasurableSet E := by
    simp_rw [E,doubleCoords_eq_pattern]
    exact exactPattern_measurable (Finset.subset_univ D) _ (fun _=>oldDouble_measurable _ _)
  have hpos : jointLaw n m j E≠0 := by
    have hpP := pAt_le_P hn hm hj
    have hp1 := hpP.trans_lt (P_lt_one hm)
    have he := @exactPattern_real (Fin n) inferInstance (fun _=>CoordRaw m)
      (fun _=>inferInstance) (fun _=>coordLaw m (side n j))
      (fun _=>coordLaw_probability hm (side_pos n j)) Finset.univ D
      (Finset.subset_univ D) (fun _=>oldDouble m (pAt n j))
      (fun _=>oldDouble_measurable _ _) (pAt n j)
      (fun _ _=>oldDouble_real hm hp.le hpP)
    have he' : (jointLaw n m j).real E =
      (pAt n j)^D.card*(1-pAt n j)^(n-D.card) := by
      simpa [jointLaw,E,doubleCoords_eq_pattern,exactPattern,
        Finset.card_univ,Fintype.card_fin,pAt] using he
    intro h
    rw [Measure.real,h,ENNReal.toReal_zero] at he'
    have hgt : 0 < (pAt n j)^D.card*(1-pAt n j)^(n-D.card) :=
      mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp1) _)
    linarith
  change E∈ae (conditionedLaw n m j D)
  rw [mem_ae_iff_prob_eq_one hE]
  unfold conditionedLaw
  exact cond_apply_self hpos (measure_ne_top _ _)

/-- Actual newly-double predicate for the selected original singles
equals the count on the complement of D under the true conditional law. -/
theorem newCount_ae_occurrence {n m j h : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) (hp : 0<pAt n j) (D : Finset (Fin n)) :
    newCount (n:=n) (m:=m) j h =ᵐ[conditionedLaw n m j D]
      occurrenceCount (Finset.univ \ D) (fun _=>oldDouble m (pAt n (j+h))) := by
  filter_upwards [conditioned_pattern_ae hn hm hj hp D] with w hw
  unfold newCount occurrenceCount occurrencePattern
  rw [hw]
  congr 1
  ext i
  simp [doubleCoords,oldDouble,pAt,side,and_comm,and_assoc,and_left_comm]

/-- Literal distribution of N_h in Lemma 3.1, independently of the tail
and ballot estimates. It covers all j-element sets D. -/
theorem conditioned_newCount_binomial {n m j h : ℕ}
    (hn : 0<n) (hm : 4≤m) (hjh : j+h≤lastScale n m)
    (hp : 0<pAt n j) (D : Finset (Fin n)) (hD : D.card=j) (k : ℕ) :
    (conditionedLaw n m j D).real {w | newCount j h w=k} =
      ((n-j).choose k:ℝ)*(F (pAt n j) (pAt n h)/(1-pAt n j))^k*
      (1-F (pAt n j) (pAt n h)/(1-pAt n j))^(n-j-k) := by
  have hj : j≤lastScale n m := by omega
  letI (i : Fin n) := conditionedFactor_probability hn hm hj hp D i
  let S := Finset.univ \ D
  let q := F (pAt n j) (pAt n h)/(1-pAt n j)
  have hq (i : Fin n) (hi : i∈S) :
      (conditionedFactor n m j D i).real (oldDouble m (pAt n (j+h)))=q := by
    have hi' : i∉D := (Finset.mem_sdiff.mp hi).2
    unfold conditionedFactor
    rw [if_neg hi',pAt_add]
    exact conditional_single_future (p:=pAt n j) (u:=pAt n h) hm hp.le (pAt_nonneg _ _)
      (by rw [←pAt_add]; exact pAt_le_P hn hm hjh)
  have he : {w : RawGrid n m | newCount j h w=k} =ᵐ[conditionedLaw n m j D]
      {w | occurrenceCount S (fun _=>oldDouble m (pAt n (j+h))) w=k} := by
    filter_upwards [newCount_ae_occurrence (h:=h) hn hm hj hp D] with w hw
    change newCount j h w=k ↔ _
    rw [hw]
  rw [measureReal_congr he,conditioned_grid_product hn hm hj hp D]
  have hcard : S.card=n-j := by
    unfold S; rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ,Fintype.card_fin,hD]
  rw [occurrenceCount_real (conditionedFactor n m j D) S _
    (fun _=>oldDouble_measurable _ _) hq,hcard]

end GridSqrt
