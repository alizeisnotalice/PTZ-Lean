import Caloric.ActualPairMediumIntegral
import Caloric.ActualPairFarOutput
import Caloric.ActualEntropyTaylor

/-! Genuine expected closure cycle measure, including its random
length, and exact three-region decomposition. The finite total mass
27 is proved from the sampled renewal gap, not a bounded-cycle premise. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Real

abbrev PalmAge := RenewalSample×ℝ

def pairAgeProduct : Measure PalmAge := renewalPalm.prod volume

def pairCycleSet : Set PalmAge := {p | 0<p.2 ∧ p.2<renewalGap p.1 0}
def pairCycleMeasure : Measure PalmAge := pairAgeProduct.restrict pairCycleSet

lemma pairCycleSet_measurable : MeasurableSet pairCycleSet :=
  (measurableSet_lt (measurable_const : Measurable (fun _:PalmAge=>(0:ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd ((renewalGap_measurable 0).comp measurable_fst))

theorem pairCycleMeasure_total : pairCycleMeasure univ=27 := by
  unfold pairCycleMeasure
  rw [Measure.restrict_apply_univ,pairAgeProduct,Measure.prod_apply pairCycleSet_measurable]
  have he (ω:RenewalSample) : (fun r:ℝ=>(ω,r))⁻¹' pairCycleSet=Ioo 0 (renewalGap ω 0) := rfl
  simp_rw [he,Real.volume_Ioo,sub_zero]
  exact renewalGap_mean_lintegral 0

instance pairCycleMeasure_finite : IsFiniteMeasure pairCycleMeasure := ⟨by rw [pairCycleMeasure_total];norm_num⟩

def pairEarlySlice : Set PalmAge := {p|p.2<pairWidth^2}
def pairMiddleSlice : Set PalmAge := {p|pairWidth^2≤p.2 ∧ p.2≤25}
def pairFarSlice : Set PalmAge := {p|25<p.2}

lemma pairEarlySlice_measurable : MeasurableSet pairEarlySlice := measurableSet_lt measurable_snd measurable_const
lemma pairMiddleSlice_measurable : MeasurableSet pairMiddleSlice :=
  (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
lemma pairFarSlice_measurable : MeasurableSet pairFarSlice := measurableSet_lt measurable_const measurable_snd

def pairEarlyVolume : Measure ℝ := volume.restrict (Ioo 0 (pairWidth^2))
def pairEarlyMeasure : Measure PalmAge := renewalPalm.prod pairEarlyVolume
def pairFarMeasure : Measure PalmAge := pairCycleMeasure.restrict pairFarSlice

instance pairEarlyVolume_finite : IsFiniteMeasure pairEarlyVolume := ⟨by
  unfold pairEarlyVolume
  rw [Measure.restrict_apply_univ,Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top⟩

instance pairEarlyMeasure_finite : IsFiniteMeasure pairEarlyMeasure := by
  unfold pairEarlyMeasure
  infer_instance

instance pairFarMeasure_finite : IsFiniteMeasure pairFarMeasure := by
  unfold pairFarMeasure
  infer_instance

theorem pairCycle_early_restrict : pairCycleMeasure.restrict pairEarlySlice=pairEarlyMeasure := by
  have hS : pairEarlySlice∩pairCycleSet=(univ:Set RenewalSample)×ˢ Ioo (0:ℝ) (pairWidth^2) := by
    ext p
    change (p.2<pairWidth^2 ∧ 0<p.2 ∧ p.2<renewalGap p.1 0) ↔ p.1∈(univ:Set RenewalSample)∧p.2∈Ioo (0:ℝ) (pairWidth^2)
    constructor
    · exact fun h=>⟨mem_univ _,h.2.1,h.1⟩
    · intro h
      exact ⟨h.2.2,h.2.1,h.2.2.trans (pairWidth_sq_lt_25.trans_le
        (show (25:ℝ)≤renewalGap p.1 0 from (by norm_num : (25:ℝ)≤26).trans (renewalGap_ge _ _)))⟩
  unfold pairCycleMeasure pairEarlyMeasure pairEarlyVolume pairAgeProduct
  rw [Measure.restrict_restrict pairEarlySlice_measurable,hS,←Measure.prod_restrict,Measure.restrict_univ]

theorem pairCycle_middle_restrict : pairCycleMeasure.restrict pairMiddleSlice=pairMediumMeasure := by
  have hS : pairMiddleSlice∩pairCycleSet=(univ:Set RenewalSample)×ˢ Icc (pairWidth^2) 25 := by
    ext p
    change ((pairWidth^2≤p.2 ∧ p.2≤25) ∧ 0<p.2 ∧ p.2<renewalGap p.1 0) ↔
      p.1∈(univ:Set RenewalSample)∧p.2∈Icc (pairWidth^2) 25
    constructor
    · exact fun h=>⟨mem_univ _,h.1⟩
    · intro h
      exact ⟨h.2,(sq_pos_of_pos pairWidth_pos).trans_le h.2.1,
        h.2.2.trans_lt ((by norm_num : (25:ℝ)<26).trans_le (renewalGap_ge _ _))⟩
  unfold pairCycleMeasure pairMediumMeasure pairMediumVolume pairMediumAge pairAgeProduct
  rw [Measure.restrict_restrict pairMiddleSlice_measurable,hS,←Measure.prod_restrict,Measure.restrict_univ,restrict_Ioo_eq_restrict_Icc]

theorem pairCycle_measure_split : pairCycleMeasure=pairEarlyMeasure+pairMediumMeasure+pairFarMeasure := by
  rw [←pairCycle_early_restrict,←pairCycle_middle_restrict]
  unfold pairFarMeasure
  have hDis : Disjoint pairEarlySlice pairMiddleSlice := by
    rw [Set.disjoint_left]
    exact fun p hp hq=>not_lt_of_ge hq.1 hp
  have hDis' : Disjoint (pairEarlySlice∪pairMiddleSlice) pairFarSlice := by
    rw [Set.disjoint_left]
    intro p hp hq
    rcases hp with hp|hp
    · exact not_lt_of_ge (hp.le.trans pairWidth_sq_lt_25.le) hq
    · exact not_lt_of_ge hp.2 hq
  rw [←Measure.restrict_union hDis pairMiddleSlice_measurable,
    ←Measure.restrict_union hDis' pairFarSlice_measurable]
  have hU : pairEarlySlice∪pairMiddleSlice∪pairFarSlice=univ := by
    ext p
    simp only [mem_union,mem_univ,iff_true]
    by_cases h:p.2<pairWidth^2
    · exact Or.inl (Or.inl h)
    · by_cases h':p.2≤25
      · exact Or.inl (Or.inr ⟨le_of_not_gt h,h'⟩)
      · exact Or.inr (lt_of_not_ge h')
  rw [hU,Measure.restrict_univ]

lemma pairCycle_age_AE : ∀ᵐ p ∂pairCycleMeasure,p∈pairCycleSet :=
  ae_restrict_mem pairCycleSet_measurable

lemma pairFar_age_AE : ∀ᵐ p ∂pairFarMeasure,p∈pairCycleSet∧25<p.2 := by
  filter_upwards [ae_mono Measure.restrict_le_self pairCycle_age_AE,
    ae_restrict_mem pairFarSlice_measurable] with p h1 h2
  exact ⟨h1,h2⟩

end Caloric.Actual
