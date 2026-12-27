import Caloric.ActualPairSteadyIdentity

/-! Whole-line unit arrival at the true right representative.
Open and closed intervals partition time off the countable actual
switches. The release and closed age parametrizations give exactly
the original Lebesgue input rather than a time-discretized model. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def pairPureLebesgueInput : Measure RenewalReleaseState :=
  Measure.map (fun t:ℝ=>(t,pairPoint false)) volume

def pairAbsoluteOpen (w:RenewalPhase) := clockOpenWindows 1 (renewalOnset w)
def pairAbsoluteClosed (w:RenewalPhase) (j:ℤ) :=
  Ioo (renewalOnset w j+1) (renewalOnset w (j+1))
def pairAbsoluteSwitches (w:RenewalPhase) :=
  Set.range (renewalOnset w)∪Set.range (fun j:ℤ=>renewalOnset w j+1)

lemma pairAbsoluteClosed_disjoint (w:RenewalPhase) :
    Pairwise (Disjoint on pairAbsoluteClosed w) := by
  intro j k hjk
  change Disjoint (pairAbsoluteClosed w j) (pairAbsoluteClosed w k)
  rw [Set.disjoint_left]
  intro t hj hk
  rcases lt_or_gt_of_ne hjk with h|h
  · have hm := (palmOnset_strictMono w.1).monotone (show j+1≤k by omega)
    unfold pairAbsoluteClosed renewalOnset at hj hk
    linarith [hj.2,hk.1]
  · have hm := (palmOnset_strictMono w.1).monotone (show k+1≤ j by omega)
    unfold pairAbsoluteClosed renewalOnset at hj hk
    linarith [hj.1,hk.2]

lemma pairAbsolute_open_closed_ae (w:RenewalPhase) :
    (pairAbsoluteOpen w)ᶜ=ᵐ[volume]⋃j:ℤ,pairAbsoluteClosed w j := by
  have hNull:volume (pairAbsoluteSwitches w)=0 := by
    apply Countable.measure_zero
    exact (countable_range _).union (countable_range _)
  have hAE:∀ᵐ t∂(volume:Measure ℝ),t∉pairAbsoluteSwitches w := ae_iff.mpr (by simpa using hNull)
  filter_upwards [hAE] with t ht
  let j:=palmCycle w.1 (w.2+t)
  have hj:=palmCycle_spec w.1 (w.2+t)
  change palmOnset w.1 j≤w.2+t ∧ w.2+t<palmOnset w.1 (j+1) at hj
  have hOn:w.2+t≠palmOnset w.1 j := by
    intro he
    apply ht
    apply Or.inl
    refine ⟨j,?_⟩
    unfold renewalOnset
    linarith
  have hCl:w.2+t≠palmOnset w.1 j+1 := by
    intro he
    apply ht
    apply Or.inr
    refine ⟨j,?_⟩
    simp only [renewalOnset]
    linarith
  have hAge:(renewalHistory t w).2=w.2+t-palmOnset w.1 j:=rfl
  constructor
  · intro h
    have hN:¬renewalActualOpenAt t w:=h
    rw [renewalActualOpenAt_age,hAge,not_and_or] at hN
    have hPos:0<w.2+t-palmOnset w.1 j:=by linarith [lt_of_le_of_ne hj.1 hOn.symm]
    have hA:1<w.2+t-palmOnset w.1 j := by
      rcases hN with hn|hn
      · exact False.elim (hn hPos)
      · have hle:=le_of_not_gt hn
        exact lt_of_le_of_ne hle (by intro he;apply hCl;linarith)
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    simp only [pairAbsoluteClosed,renewalOnset,mem_Ioo]
    constructor <;> linarith [hj.2]
  · intro h
    obtain ⟨k,hk⟩:=mem_iUnion.mp h
    simp only [pairAbsoluteClosed,renewalOnset,mem_Ioo] at hk
    have hcy:palmCycle w.1 (w.2+t)=k := by
      apply (palmCycle_eq_iff _ _ _).2
      constructor <;> linarith [hk.1,hk.2]
    change ¬renewalActualOpenAt t w
    rw [renewalActualOpenAt_age]
    have he:(renewalHistory t w).2=w.2+t-palmOnset w.1 k := by
      change w.2+t-palmOnset w.1 (palmCycle w.1 (w.2+t))=_
      rw [hcy]
    rw [he]
    intro h
    linarith [h.2,hk.1]

theorem pairDirectOpen_integral (w:RenewalPhase) {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairDirectOpen w)=∫⁻t in pairAbsoluteOpen w,g (t,pairPoint false) := by
  unfold pairDirectOpen
  rw [pairReleaseWeightMeasure_integral w pairUnitWeights (fun _ _=>measurable_const) hg,ENNReal.tsum_prod']
  simp only [tsum_fintype,Fintype.sum_bool,pairUnitWeights,if_pos rfl,if_true,if_neg (by decide : true≠false),
    one_mul,zero_mul,lintegral_zero,zero_add]
  unfold pairAbsoluteOpen clockOpenWindows
  rw [lintegral_iUnion (fun _=>measurableSet_Ioo)]
  · apply tsum_congr
    intro j
    let F (t:ℝ):=g (t,pairPoint false)
    have hF:Measurable F:=hg.comp (measurable_id.prodMk measurable_const)
    change (∫⁻h in Ioo (0:ℝ) 1,F (renewalOnset w j+1-h))=_
    rw [←lintegral_reflected_unit_interval _ hF,show renewalOnset w j+1-1=renewalOnset w j by ring]
  · intro i j hij
    change Disjoint (Ioo (renewalOnset w i) (renewalOnset w i+1)) (Ioo (renewalOnset w j) (renewalOnset w j+1))
    rw [Set.disjoint_left]
    intro t hi hj
    rcases lt_or_gt_of_ne hij with h|h
    · have hGap:=palmOnset_gap w.1 h
      have hOne:(1:ℝ)≤(j:ℝ)-i:=by exact_mod_cast (show (1:ℤ)≤ j-i by omega)
      unfold renewalOnset at hi hj
      linarith [hi.2,hj.1]
    · have hGap:=palmOnset_gap w.1 h
      have hOne:(1:ℝ)≤(i:ℝ)-j:=by exact_mod_cast (show (1:ℤ)≤ i-j by omega)
      unfold renewalOnset at hi hj
      linarith [hi.1,hj.2]

theorem pairDirectClosed_integral (w:RenewalPhase) {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairDirectClosed w)=∫⁻t in (pairAbsoluteOpen w)ᶜ,g (t,pairPoint false) := by
  unfold pairDirectClosed
  rw [pairClosedWeightMeasure_integral w pairUnitWeights (fun _ _=>measurable_const) hg,ENNReal.tsum_prod']
  simp only [tsum_fintype,Fintype.sum_bool,pairUnitWeights,if_pos rfl,if_true,if_neg (by decide : true≠false),
    one_mul,zero_mul,lintegral_zero,zero_add]
  rw [Measure.restrict_congr_set (pairAbsolute_open_closed_ae w),
    lintegral_iUnion (fun j=>show MeasurableSet (pairAbsoluteClosed w j) from measurableSet_Ioo) (pairAbsoluteClosed_disjoint w)]
  apply tsum_congr
  intro j
  let F (t:ℝ):=g (t,pairPoint false)
  have hF:Measurable F:=hg.comp (measurable_id.prodMk measurable_const)
  change (∫⁻r in Ioo 0 (renewalGap w.1 j-1),F (renewalOnset w j+1+r))=_
  rw [←lintegral_translated_open_interval _ _ hF]
  have he:renewalOnset w j+1+(renewalGap w.1 j-1)=renewalOnset w (j+1) := by
    unfold renewalOnset
    rw [palmOnset_succ]
    ring
  rw [he]
  rfl

theorem actual_pair_unit_input_partition (w:RenewalPhase) :
    pairPureLebesgueInput=pairDirectOpen w+pairDirectClosed w := by
  apply Measure.ext_of_lintegral
  intro g hg
  unfold pairPureLebesgueInput
  have hF:Measurable (fun t:ℝ=>(t,pairPoint false)):=measurable_id.prodMk measurable_const
  rw [lintegral_map hg hF,lintegral_add_measure,
    pairDirectOpen_integral w hg,pairDirectClosed_integral w hg,
    ←lintegral_add_measure]
  have hM:MeasurableSet (pairAbsoluteOpen w) := (clockOpenWindows_open 1 (renewalOnset w)).measurableSet
  rw [Measure.restrict_add_restrict_compl hM]

end Caloric.Actual
