import GridSqrt.GridSampling

/-! Literal conditional last-level event and actual unconditional
probability lower bound at each compact dimension scale. Draft. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory ProbabilityTheory Set Filter Real Finset
open scoped ENNReal BigOperators

theorem jointLaw_support {n m j : ℕ} (hm : 4≤m) :
    ∀ᵐ w ∂jointLaw n m j,∀ i,(w i).1∈Icc 0 (P m) ∧
      (w i).2.2∈Icc (-side n j/2) (side n j/2) := by
  letI (i : Fin n) := coordLaw_probability hm (side_pos n j)
  unfold jointLaw
  apply eventually_all.2
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n=>coordLaw m (side n j))
    (i:=i)).eventually (coord_ae_support hm _ (side_pos _ _))

theorem sampled_grid_average_pos {n m j : ℕ} (hm : 4≤m) (w : RawGrid n m)
    (hw : ∀ i,(w i).2.2∈Icc (-side n j/2) (side n j/2)) :
    0<measureAverage (gridMeasure m (gridOfRaw w)) (side n j) (centerOfRaw w) := by
  have hpos (i : Fin n) : 0<capture m (gridOfRaw w i) (side n j) (centerOfRaw w i) := by
    apply Finset.card_pos.mpr
    exact ⟨(w i).2.1,sample_site_mem (hw i)⟩
  unfold measureAverage
  rw [gridMeasure_cube]
  have hmass : 0<weight n m := by unfold weight; exact ENNReal.ofReal_pos.mpr (by positivity)
  exact ENNReal.div_pos (mul_ne_zero hmass.ne' (by
      have h := Finset.prod_pos (s:=Finset.univ) (fun i _=>hpos i)
      exact_mod_cast h.ne')) ENNReal.ofReal_ne_top

/-- At the actual conditioned grid, the positive original average and
cardinality constraints hold almost surely. The strict future
conditions are exactly no returns of the newly double count. -/
theorem actualLate_iff_conditional_returns {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) (hp : 0<pAt n j) (D : Finset (Fin n)) (hD : D.card=j) :
    actualLateEvent (n:=n) (m:=m) j =ᵐ[conditionedLaw n m j D]
      {w | ∀ h : ℕ,1≤h→j+h≤lastScale n m→newCount j h w<h} := by
  have hs : ∀ᵐ w ∂conditionedLaw n m j D,∀ i,(w i).1∈Icc 0 (P m) ∧
      (w i).2.2∈Icc (-side n j/2) (side n j/2) :=
    cond_absolutelyContinuous.ae_le (jointLaw_support hm)
  filter_upwards [hs,conditioned_pattern_ae hn hm hj hp D] with w hw hpat
  have hpos := sampled_grid_average_pos hm w (fun i=>(hw i).2)
  have hcount : doubleCount j w=j := by unfold doubleCount;rw [hpat,hD]
  have hpersist (h : ℕ) (hh : j+h≤lastScale n m) :
      doubleCoords j w⊆doubleCoords (j+h) w := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact rawDouble_persist hn hm (j:=j) (h:=0) (k:=h) (Nat.zero_le _) hh (w i)
      (powTwo_one_le (hw i).1.1) (by simpa using he)
  have he (h : ℕ) (hh : j+h≤lastScale n m) :
      doubleCount (j+h) w=j+newCount j h w := by
    unfold newCount doubleCount
    rw [Finset.card_sdiff_of_subset (hpersist h hh),hpat,hD]
    have hc := Finset.card_le_card (hpersist h hh)
    rw [hpat,hD] at hc
    omega
  -- The full predicate is a conjunction; expand definition.
  change (0<measureAverage (gridMeasure m (gridOfRaw w)) (side n j) (centerOfRaw w) ∧
      doubleCount j w=j ∧ ∀ h,1≤h→j+h≤lastScale n m→doubleCount (j+h) w<j+h) ↔ _
  simp only [hpos,hcount,true_and]
  constructor
  · intro hgood h hh hhJ
    have h' := hgood h hh hhJ
    rw [he h hhJ] at h'
    omega
  · intro hgood h hh hhJ
    rw [he h hhJ]
    have h' := hgood h hh hhJ
    omega

theorem conditional_late_lower {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hjH : j+halfWindow n≤lastScale n m) (hp : 0<pAt n j)
    (hH : 0<halfWindow n) (hG : shortGamma n j (halfWindow n)<1)
    (haux : (halfWindow n:ℝ)*(shortGamma n j (halfWindow n)/((n-j:ℕ):ℝ))≤1)
    (D : Finset (Fin n)) (hD : D.card=j) :
    1-shortGamma n j (halfWindow n)-tailBound m n≤
      (conditionedLaw n m j D).real (actualLateEvent (m:=m) j) := by
  have hj : j≤lastScale n m := by omega
  let μ := conditionedLaw n m j D
  letI : IsProbabilityMeasure μ := conditioned_grid_probability hn hm hj hp D
  let A := shortEvent (n:=n) (m:=m) j (halfWindow n)
  let B := longEvent (n:=n) (m:=m) j
  let E : Set (RawGrid n m) :=
    {w | ∀ h : ℕ,1≤h→j+h≤lastScale n m→newCount j h w<h}
  have hsub : A⊆E∪B := by
    intro w hw
    by_cases he : w∈E
    · exact Or.inl he
    · right
      change ¬(∀ h,1≤h→j+h≤lastScale n m→newCount j h w<h) at he
      push_neg at he
      obtain ⟨h,hh,hhJ,hbad⟩ := he
      have hgt : halfWindow n<h := by
        by_contra! hle
        exact (not_lt_of_ge hbad) (hw h hh hle)
      exact ⟨h,hgt,hhJ,hbad⟩
  have he := (measureReal_mono hsub (measure_ne_top μ _)).trans
    (measureReal_union_le (μ:=μ) E B)
  have hshort := short_range_finite hn hm hjH hp hH hG haux D hD
  have hlong := conditional_long_bound hn hm hp D hD
  have he' : μ.real E=μ.real (actualLateEvent (m:=m) j) :=
    (measureReal_congr (actualLate_iff_conditional_returns hn hm hj hp D hD)).symm
  rw [he'] at he
  change 1-shortGamma n j (halfWindow n)-tailBound m n≤_
  linarith


theorem actualLate_measurable (n m j : ℕ) :
    MeasurableSet (actualLateEvent (n:=n) (m:=m) j) := by
  let G (w : RawGrid n m) : Point n×Point n :=
    (fun i=>(w i).1,centerOfRaw w)
  have hg : Measurable G :=
    (measurable_pi_iff.2 fun i=>measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.2 fun i=>(rawCenter_measurable m).comp (measurable_pi_apply i))
  have he : actualLateEvent (n:=n) (m:=m) j=G ⁻¹' jointLate n m j := rfl
  rw [he]
  exact hg (jointLate_measurable _ _ _)

theorem doublePattern_measurable (n m j : ℕ) (D : Finset (Fin n)) :
    MeasurableSet {w : RawGrid n m | doubleCoords j w=D} := by
  simp_rw [doubleCoords_eq_pattern]
  exact exactPattern_measurable (Finset.subset_univ D) _ (fun _=>oldDouble_measurable _ _)

theorem doublePattern_real {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) (D : Finset (Fin n)) :
    (jointLaw n m j).real {w | doubleCoords j w=D} =
      (pAt n j)^D.card*(1-pAt n j)^(n-D.card) := by
  let μ : Fin n→Measure (CoordRaw m) := fun _=>coordLaw m (side n j)
  letI (i : Fin n) : IsProbabilityMeasure (μ i) :=
    coordLaw_probability hm (side_pos _ _)
  have he := @exactPattern_real (Fin n) inferInstance (fun _=>CoordRaw m)
    (fun _=>inferInstance) μ (fun _=>coordLaw_probability hm (side_pos n j))
    Finset.univ D (Finset.subset_univ D)
    (fun _=>oldDouble m (pAt n j)) (fun _=>oldDouble_measurable _ _)
    (pAt n j) (fun _ _=>oldDouble_real hm (pAt_nonneg _ _) (pAt_le_P hn hm hj))
  simpa [jointLaw,μ,doubleCoords_eq_pattern,exactPattern,Finset.card_univ,Fintype.card_fin,pAt] using he

/-- The exact weighted relation between each conditional probability
and its disjoint joint event. -/
theorem conditional_multiply_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A E : Set Ω)
    (hA : MeasurableSet A) (hp : 0<μ.real A) :
    μ.real A * (cond μ A).real E=μ.real (A∩E) := by
  have he : (cond μ A).real E=(μ.real A)⁻¹*μ.real (A∩E) := by
    unfold Measure.real
    rw [cond_apply hA,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [he,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

/-- Actual last-level probability at size n, with the precise
binomial mass and the uniform short-minus-long safety probability.
No asymptotic estimate or artificial independent event assumed. -/
theorem jointLate_lower {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hjH : j+halfWindow n≤lastScale n m) (hp : 0<pAt n j)
    (hH : 0<halfWindow n) (hG : shortGamma n j (halfWindow n)<1)
    (haux : (halfWindow n:ℝ)*(shortGamma n j (halfWindow n)/((n-j:ℕ):ℝ))≤1) :
    (jointLaw n m j).real (actualLateEvent (m:=m) j) ≥
      (1-shortGamma n j (halfWindow n)-tailBound m n)*
        binWeight n (pAt n j) j := by
  have hj : j≤lastScale n m := by omega
  have hp1 := pAt_lt_one hn hm hj
  let μ := jointLaw n m j
  letI : IsProbabilityMeasure μ := jointLaw_probability hm
  let E := actualLateEvent (n:=n) (m:=m) j
  let S := (Finset.univ : Finset (Fin n)).powersetCard j
  let A (D : Finset (Fin n)) := {w : RawGrid n m | doubleCoords j w=D}
  let l := 1-shortGamma n j (halfWindow n)-tailBound m n
  let v := (pAt n j)^j*(1-pAt n j)^(n-j)
  have hD (D : Finset (Fin n)) (h : D∈S) : D.card=j :=
    (Finset.mem_powersetCard.mp h).2
  have hA (D : Finset (Fin n)) : MeasurableSet (A D) := doublePattern_measurable _ _ _ _
  have hmass (D : Finset (Fin n)) (h : D∈S) : μ.real (A D)=v := by
    unfold μ A v
    rw [doublePattern_real hn hm hj,hD D h]
  have hpos : 0<v := by
    unfold v
    exact mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp1) _)
  have hdisj : PairwiseDisjoint (↑S : Set (Finset (Fin n))) (fun D=>A D∩E) := by
    intro D hD D' hD' hne
    change Disjoint (A D∩E) (A D'∩E)
    rw [Set.disjoint_left]
    intro w hw hw'
    exact hne (hw.1.symm.trans hw'.1)
  have hsub : (⋃ D∈S,A D∩E)⊆E := by
    intro w hw
    simp only [mem_iUnion] at hw
    obtain ⟨D,hD,hw⟩ := hw
    exact hw.2
  have he := measureReal_mono hsub (measure_ne_top μ E)
  rw [measureReal_biUnion_finset hdisj (fun D _=>(hA D).inter (actualLate_measurable _ _ _))] at he
  have hterm (D : Finset (Fin n)) (h : D∈S) : l*v≤μ.real (A D∩E) := by
    have hl := conditional_late_lower hn hm hjH hp hH hG haux D (hD D h)
    have hm' := conditional_multiply_real μ (A D) E (hA D) (by rw [hmass _ h]; exact hpos)
    change μ.real (A D)*(conditionedLaw n m j D).real E=μ.real (A D∩E) at hm'
    rw [hmass _ h] at hm'
    rw [←hm',mul_comm l v]
    exact mul_le_mul_of_nonneg_left hl hpos.le
  have hsum := Finset.sum_le_sum (s:=S) hterm
  refine le_trans ?_ (hsum.trans he)
  have hs : S.card=n.choose j := by
    unfold S;rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  rw [Finset.sum_const,nsmul_eq_mul,hs]
  unfold binWeight v l
  ring_nf
  exact le_rfl

end GridSqrt
