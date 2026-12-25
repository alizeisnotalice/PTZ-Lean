import R466.ActualWeakCover
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace R466
open Set MeasureTheory Metric Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- Actual averages on a countable family of actual positive-radius balls.
The later geometry selects a dense set of centres and dyadic radii. -/
def ballAverage {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ:Measure X) (c:X) (r:ℝ) (f:X→ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x in closedBall c r,f x ∂μ)/μ (closedBall c r)

def countableBallMax {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ:Measure X) (c:ι→X) (r:ι→ℝ) (f:X→ℝ≥0∞) (x:X) : ℝ≥0∞ :=
  ⨆ i, (closedBall (c i) (r i)).indicator (fun _=>ballAverage μ (c i) (r i) f) x

theorem countableBallMax_measurable {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι] (μ:Measure X) (c:ι→X) (r:ι→ℝ) (f:X→ℝ≥0∞) :
    Measurable (countableBallMax μ c r f) := by
  unfold countableBallMax
  exact Measurable.iSup (fun i=>measurable_const.indicator measurableSet_closedBall)

theorem ballAverage_const_bound {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ:Measure X) (c:X) (r:ℝ) (f:X→ℝ≥0∞) (p:ℝ≥0∞)
    (hμ0:μ (closedBall c r)≠0) (hμt:μ (closedBall c r)≠∞) (hf:∀ x,f x≤p) :
    ballAverage μ c r f≤p := by
  unfold ballAverage
  apply (ENNReal.div_le_iff_le_mul (Or.inl hμ0) (Or.inl hμt)).mpr
  exact (lintegral_mono (f:=f) (g:=fun _=>p) hf).trans_eq (by rw [lintegral_const,Measure.restrict_apply_univ])

theorem countableBallMax_bound {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ:Measure X) (c:ι→X) (r:ι→ℝ)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    (f:X→ℝ≥0∞) (p:ℝ≥0∞) (hf:∀ x,f x≤p) :
    ∀ x,countableBallMax μ c r f x≤p := by
  intro x
  apply iSup_le
  intro i
  by_cases h:x∈closedBall (c i) (r i)
  · rw [indicator_of_mem h]
    exact ballAverage_const_bound μ _ _ f p (hμ0 i) (hμt i) hf
  · simp [indicator_of_notMem h]

theorem countableBallMax_weak {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι]
    (μ:Measure X) (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (c:ι→X) (r:ι→ℝ) (hr:∀ i,0≤r i)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    (f:X→ℝ≥0∞) (l:ℝ≥0∞) :
    l*μ {x|l<countableBallMax μ c r f x}≤C*∫⁻ x,f x ∂μ := by
  classical
  let J:={i:ι|l<ballAverage μ (c i) (r i) f}
  have he:{x|l<countableBallMax μ c r f x}=⋃ i:J,closedBall (c i.val) (r i.val):=by
    ext x
    change l<(⨆ i, (closedBall (c i) (r i)).indicator (fun _=>ballAverage μ (c i) (r i) f) x)↔_
    rw [lt_iSup_iff,mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      have hx:x∈closedBall (c i) (r i):=by
        by_contra hn
        rw [indicator_of_notMem hn] at hi
        exact (not_lt_of_ge (zero_le _)) hi
      rw [indicator_of_mem hx] at hi
      exact ⟨⟨i,hi⟩,hx⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,by rw [indicator_of_mem hi];exact i.2⟩
  rw [he]
  by_cases hJn:Nonempty J
  · haveI:=hJn
    obtain ⟨e,he⟩:=exists_surjective_nat J
    have hU: (⋃ i:J,closedBall (c i.val) (r i.val))=⋃ j:ℕ,closedBall (c (e j).val) (r (e j).val):=by
      rw [←he.iUnion_comp]
    rw [hU]
    apply actual_countable_ball_weak_cover μ C hC _ _ (fun j=>hr (e j).val) f l
    intro j
    have H: l≤ballAverage μ (c (e j).val) (r (e j).val) f:=(e j).2.le
    exact mul_comm l _ ▸ (ENNReal.le_div_iff_mul_le (Or.inl (hμ0 _)) (Or.inl (hμt _))).mp H
  · haveI : IsEmpty J:=not_nonempty_iff.mp hJn
    simp

/-- The exact high/low truncation argument used for the strong norm. -/
theorem countableBallMax_truncated_level {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X]
    (μ:Measure X) (c:ι→X) (r:ι→ℝ)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    (f:X→ℝ≥0∞) (hf:Measurable f) (l:ℝ≥0∞) :
    {x|l+l<countableBallMax μ c r f x}⊆
      {x|l<countableBallMax μ c r ({x|l<f x}.indicator f) x} := by
  classical
  intro x hx
  change l+l<(⨆ i,(closedBall (c i) (r i)).indicator (fun _=>ballAverage μ (c i) (r i) f) x) at hx
  obtain ⟨i,hi⟩:=lt_iSup_iff.mp hx
  have hxB:x∈closedBall (c i) (r i):=by
    by_contra hn
    rw [indicator_of_notMem hn] at hi
    exact (not_lt_of_ge (zero_le _)) hi
  rw [indicator_of_mem hxB] at hi
  let g:={x|l<f x}.indicator f
  let h:={x|f x≤l}.indicator f
  have hg:Measurable g:=hf.indicator (measurableSet_lt measurable_const hf)
  have hh:Measurable h:=hf.indicator (measurableSet_le hf measurable_const)
  have hfh: f=fun x=>g x+h x :=by
    funext x
    by_cases he:l<f x
    · have hn:¬f x≤l:=not_le.mpr he
      simp [g,h,he,hn]
    · simp [g,h,he,le_of_not_gt he]
  have hB:ballAverage μ (c i) (r i) f=ballAverage μ (c i) (r i) g+ballAverage μ (c i) (r i) h:=by
    unfold ballAverage
    conv_lhs=>rw [hfh,lintegral_add_left' hg.aemeasurable]
    rw [ENNReal.add_div]
  have hhB:ballAverage μ (c i) (r i) h≤l:=ballAverage_const_bound μ _ _ h l (hμ0 i) (hμt i) (fun x=>by
    by_cases he:f x≤l <;> simp [h,he])
  have hgl:l<ballAverage μ (c i) (r i) g:=by
    by_cases hn:l<ballAverage μ (c i) (r i) g
    · exact hn
    · exfalso
      have H:ballAverage μ (c i) (r i) f≤l+l:=by rw [hB];exact add_le_add (le_of_not_gt hn) hhB
      exact not_lt_of_ge H hi
  exact hgl.trans_le (le_iSup_of_le i (by rw [indicator_of_mem hxB]))

end
end R466
