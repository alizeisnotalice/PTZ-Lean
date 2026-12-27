import Caloric.ActualPairReleaseFlow

/-! Actual closed-output gate: switches are a genuine countable null
set for the static first-attempt time density. All intervening closed
phases are disjoint and translated dest the physical closure age. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def pairClosedWindowAge (w:RenewalPhase) (i j:ℤ) : Set ℝ :=
  Ioo (renewalOnset w j-renewalOnset w i) (renewalOnset w (j+1)-renewalOnset w i-1)

def pairSwitchAges (w:RenewalPhase) (i:ℤ) : Set ℝ :=
  Set.range (fun j:ℤ=>renewalOnset w j-renewalOnset w i-1)∪
  Set.range (fun j:ℤ=>renewalOnset w j-renewalOnset w i)

lemma pairSwitchAges_null (w:RenewalPhase) (i:ℤ) : volume (pairSwitchAges w i)=0 := by
  apply Countable.measure_zero
  exact (countable_range _).union (countable_range _)

lemma pairClosedWindowAge_measurable (w:RenewalPhase) (i j:ℤ) :
    MeasurableSet (pairClosedWindowAge w i j) := measurableSet_Ioo

lemma pairClosedWindowAge_disjoint (w:RenewalPhase) (i:ℤ) :
    Pairwise (Disjoint on pairClosedWindowAge w i) := by
  intro j k hjk
  change Disjoint (pairClosedWindowAge w i j) (pairClosedWindowAge w i k)
  rw [Set.disjoint_left]
  intro r hj hk
  rcases lt_or_gt_of_ne hjk with h|h
  · have hm := (palmOnset_strictMono w.1).monotone (show j+1≤k by omega)
    unfold pairClosedWindowAge at hj hk
    unfold renewalOnset at hj hk
    linarith [hj.2,hk.1]
  · have hm := (palmOnset_strictMono w.1).monotone (show k+1≤j by omega)
    unfold pairClosedWindowAge at hj hk
    unfold renewalOnset at hj hk
    linarith [hj.1,hk.2]

lemma pairClosedGate_iff_off_switch (w:RenewalPhase) (i:ℤ) {r:ℝ}
    (hr:r∉pairSwitchAges w i) :
    pairAttemptGate false w i r↔r∈⋃j:ℤ,pairClosedWindowAge w i j := by
  let u:=renewalOnset w i+1+r
  let j:=palmCycle w.1 (w.2+u)
  have hj:=palmCycle_spec w.1 (w.2+u)
  change palmOnset w.1 j≤w.2+u ∧ w.2+u<palmOnset w.1 (j+1) at hj
  have hOn : w.2+u≠palmOnset w.1 j := by
    intro he
    apply hr
    apply Or.inl
    refine ⟨j,?_⟩
    simp only [u,renewalOnset] at he ⊢
    linarith
  have hCl : w.2+u≠palmOnset w.1 j+1 := by
    intro he
    apply hr
    apply Or.inr
    refine ⟨j,?_⟩
    simp only [u,renewalOnset] at he ⊢
    linarith
  have hAge : (renewalHistory u w).2=w.2+u-palmOnset w.1 j:=rfl
  constructor
  · intro h
    have hN : ¬renewalActualOpenAt u w:=h
    rw [renewalActualOpenAt_age,hAge,not_and_or] at hN
    have hPos:0<w.2+u-palmOnset w.1 j:=by linarith [lt_of_le_of_ne hj.1 hOn.symm]
    have hA : 1<w.2+u-palmOnset w.1 j := by
      rcases hN with hn|hn
      · exact False.elim (hn hPos)
      · have hle:=le_of_not_gt hn
        exact lt_of_le_of_ne hle (by intro hEq;apply hCl;linarith)
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    simp only [pairClosedWindowAge,u,renewalOnset,mem_Ioo] at hA hj ⊢
    constructor <;> linarith
  · rintro h
    obtain ⟨k,hk⟩:=mem_iUnion.mp h
    have hcy : palmCycle w.1 (w.2+u)=k := by
      apply (palmCycle_eq_iff _ _ _).2
      simp only [pairClosedWindowAge,u,renewalOnset,mem_Ioo] at hk ⊢
      constructor <;> linarith [hk.1,hk.2]
    change ¬renewalActualOpenAt u w
    rw [renewalActualOpenAt_age]
    have he : (renewalHistory u w).2=w.2+u-palmOnset w.1 k := by
      change w.2+u-palmOnset w.1 (palmCycle w.1 (w.2+u))=_
      rw [hcy]
    rw [he]
    simp only [pairClosedWindowAge,u,renewalOnset,mem_Ioo] at hk
    intro h
    simp only [u,renewalOnset] at h
    linarith [h.2,hk.1]

lemma pairClosedGate_measure_ae (w:RenewalPhase) (i:ℤ) :
    {r|pairAttemptGate false w i r}=ᵐ[volume](⋃j:ℤ,pairClosedWindowAge w i j) := by
  have hAE : ∀ᵐr ∂(volume:Measure ℝ),r∉pairSwitchAges w i := by
    exact ae_iff.mpr (by simpa using pairSwitchAges_null w i)
  filter_upwards [hAE] with r hr
  exact pairClosedGate_iff_off_switch w i hr

theorem lintegral_translated_open_interval (d L:ℝ) {F:ℝ→ℝ≥0∞} (hF:Measurable F) :
    (∫⁻r in Ioo d (d+L),F r)=(∫⁻h in Ioo 0 L,F (d+h)) := by
  let G (x:ℝ):=d+x
  have hP : MeasurePreserving G volume volume := measurePreserving_add_left _ d
  have hSet : G⁻¹' Ioo d (d+L)=Ioo 0 L := by
    ext x
    change d<d+x∧d+x<d+L↔0<x∧x<L
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  calc
    _=∫⁻r,F r∂(Measure.map G (volume:Measure ℝ)).restrict (Ioo d (d+L)) := by rw [hP.map_eq]
    _=∫⁻r,F r∂Measure.map G ((volume:Measure ℝ).restrict (Ioo 0 L)) := by
      rw [Measure.restrict_map hP.measurable measurableSet_Ioo,hSet]
    _=_ := lintegral_map hF hP.measurable

theorem actual_pair_closedAttempt_integral (w:RenewalPhase) (i:ℤ) (origin dest:Bool) (h:ℝ)
    {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairAttemptTransport false w i origin h dest)=
      ∑'j:ℤ,∫⁻r in actualPairClosedAge w.1 j,
        pairLabelAttempt dest origin h (actualPairReceivedAge w.1 i j r)*g (pairAgeState w j dest r) := by
  rw [pairAttempt_lintegral false w i origin dest h hg,
    Measure.restrict_congr_set (pairClosedGate_measure_ae w i),
    lintegral_iUnion (pairClosedWindowAge_measurable w i) (pairClosedWindowAge_disjoint w i)]
  apply tsum_congr
  intro j
  let F (r:ℝ):=pairLabelAttempt dest origin h r*g (pairAgeState w i dest r)
  have hF:Measurable F := ((pairLabelAttempt_measurable dest origin).comp
    (measurable_const.prodMk measurable_id)).mul (hg.comp (pairAgeState_measurable w i dest))
  have he : renewalOnset w (j+1)-renewalOnset w i-1=
      renewalOnset w j-renewalOnset w i+(renewalGap w.1 j-1) := by
    unfold renewalOnset
    rw [palmOnset_succ]
    ring
  unfold pairClosedWindowAge
  rw [he]
  change (∫⁻r in Ioo _ _,F r)=_
  rw [lintegral_translated_open_interval _ _ hF]
  unfold actualPairClosedAge
  apply lintegral_congr
  intro r
  unfold F
  have hT : renewalOnset w j-renewalOnset w i+r=actualPairReceivedAge w.1 i j r := by
    unfold renewalOnset actualPairReceivedAge;ring
  have hState : pairAgeState w i dest (renewalOnset w j-renewalOnset w i+r)=pairAgeState w j dest r := by
    apply Prod.ext
    · unfold pairAgeState;ring
    · rfl
  rw [hState,hT]

end Caloric.Actual
