import Caloric.ActualRenewalFiltration
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Actual accepted-onset hazard at countably valued stopping times.
The assumptions are genuine measurability at each attained stopping
cell (both the input and horizon). Doob--Dynkin is proved in Mathlib;
the actual discrete law follows from summing disjoint physical cells. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

def renewalHazardWeight (d:ℝ):ℝ≥0∞:=ENNReal.ofReal (1-exp (-d))

theorem renewalHazardWeight_measurable:Measurable renewalHazardWeight:=by
  unfold renewalHazardWeight;fun_prop

theorem renewalHazardWeight_zero:renewalHazardWeight 0=0:=by simp [renewalHazardWeight]

/-- Actual discrete stopping receiver, with explicit stopped-cell
measurability in the verified natural renewal filtration. -/
theorem actual_renewal_hazard_countable_stop
    {I:Type*}[Countable I][MeasurableSpace I][MeasurableSingletonClass I]
    (K:RenewalPhase→I)(hK:Measurable K)(T:I→ℝ)
    (F:RenewalPhase→ℝ≥0∞)(D:RenewalPhase→ℝ)(hD0:∀w,0≤D w)
    (hF:∀i,Measurable[renewalPastFiltration (T i)] ((K⁻¹' {i}).indicator F))
    (hD:∀i,Measurable[renewalPastFiltration (T i)] ((K⁻¹' {i}).indicator D)):
    (∫⁻w,{w|renewalNextDelay (T (K w)) w≤D w}.indicator F w ∂renewalClockMeasure)≤
        ∫⁻w,F w*renewalHazardWeight (D w) ∂renewalClockMeasure:=by
  let A(i:I):Set RenewalPhase:=K⁻¹' {i}
  let L:RenewalPhase→ℝ≥0∞:={w|renewalNextDelay (T (K w)) w≤D w}.indicator F
  let R:RenewalPhase→ℝ≥0∞:=fun w=>F w*renewalHazardWeight (D w)
  have hAM:∀i,MeasurableSet (A i):=fun i=>hK (measurableSet_singleton i)
  have hAD:Pairwise (Disjoint on A):=by
    intro i j hij
    change Disjoint (A i) (A j)
    rw [Set.disjoint_left]
    intro w hi hj
    exact hij ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj))
  have hAU:(⋃i,A i)=univ:=by
    ext w
    constructor
    · simp
    · intro _
      exact mem_iUnion.mpr ⟨K w,Set.mem_singleton (K w)⟩
  have hCell:∀i,
      (∫⁻w in A i,L w ∂renewalClockMeasure)≤∫⁻w in A i,R w ∂renewalClockMeasure:=by
    intro i
    let Fi:= (A i).indicator F
    let Di:= (A i).indicator D
    have hFi:Measurable[MeasurableSpace.comap (renewalHistory (T i)) inferInstance] Fi:=hF i
    have hDi:Measurable[MeasurableSpace.comap (renewalHistory (T i)) inferInstance] Di:=hD i
    obtain ⟨f,hf,hfEq⟩:=hFi.exists_eq_measurable_comp
    obtain ⟨d,hd,hdEq⟩:=hDi.exists_eq_measurable_comp
    let d':RenewalPastView→ℝ:=fun v=>max 0 (d v)
    have hd':Measurable d':=measurable_const.max hd
    have hd0:∀v,0≤d' v:=fun _=>le_max_left _ _
    have heF:∀w,Fi w=f (renewalHistory (T i) w):=fun w=>congrFun hfEq w
    have heD:∀w,Di w=d' (renewalHistory (T i) w):=by
      intro w
      have hh:0≤Di w:=by
        by_cases hw:w∈A i
        · change 0≤(A i).indicator D w;rw [indicator_of_mem hw];exact hD0 w
        · simp [Di,hw]
      have hEq:=congrFun hdEq w
      change Di w=d (renewalHistory (T i) w) at hEq
      unfold d'
      rw [←hEq,max_eq_right hh]
    have H:=actual_renewal_hazard_at_time (T i) f hf d' hd' hd0
    have hL:(fun w:RenewalPhase=>{w|renewalNextDelay (T i) w≤d' (renewalHistory (T i) w)}.indicator
        (fun w=>f (renewalHistory (T i) w)) w)=(A i).indicator L:=by
      funext w
      by_cases hw:w∈A i
      · have hKi:K w=i:=Set.mem_singleton_iff.mp hw
        have hFw:f (renewalHistory (T i) w)=F w:=(heF w).symm.trans (indicator_of_mem hw F)
        have hDw:d' (renewalHistory (T i) w)=D w:=(heD w).symm.trans (indicator_of_mem hw D)
        rw [indicator_of_mem hw]
        unfold L
        by_cases he:renewalNextDelay (T i) w≤D w
        · rw [indicator_of_mem (show renewalNextDelay (T i) w≤d' (renewalHistory (T i) w) from hDw.symm ▸ he),
            indicator_of_mem (show renewalNextDelay (T (K w)) w≤D w from hKi.symm ▸ he),hFw]
        · rw [indicator_of_notMem (show ¬renewalNextDelay (T i) w≤d' (renewalHistory (T i) w) from hDw.symm ▸ he),
            indicator_of_notMem (show ¬renewalNextDelay (T (K w)) w≤D w from hKi.symm ▸ he)]
      · have hFw:f (renewalHistory (T i) w)=0:=(heF w).symm.trans (indicator_of_notMem hw F)
        rw [indicator_of_notMem hw]
        by_cases he:renewalNextDelay (T i) w≤d' (renewalHistory (T i) w)
        · rw [indicator_of_mem he,hFw]
        · rw [indicator_of_notMem he]
    have hR:(fun w:RenewalPhase=>f (renewalHistory (T i) w)*
        renewalHazardWeight (d' (renewalHistory (T i) w)))=(A i).indicator R:=by
      funext w
      by_cases hw:w∈A i
      · rw [indicator_of_mem hw]
        have hFw:f (renewalHistory (T i) w)=F w:=(heF w).symm.trans (indicator_of_mem hw F)
        have hDw:d' (renewalHistory (T i) w)=D w:=(heD w).symm.trans (indicator_of_mem hw D)
        rw [hFw,hDw]
      · rw [indicator_of_notMem hw,(heF w).symm.trans (indicator_of_notMem hw F),zero_mul]
    change (∫⁻w,{w|renewalNextDelay (T i) w≤d' (renewalHistory (T i) w)}.indicator
       (fun w=>f (renewalHistory (T i) w)) w ∂renewalClockMeasure)≤
       ∫⁻w,f (renewalHistory (T i) w)*renewalHazardWeight (d' (renewalHistory (T i) w))
         ∂renewalClockMeasure at H
    rw [hL,hR,lintegral_indicator (hAM i),lintegral_indicator (hAM i)] at H
    exact H
  have hLeft:(∫⁻w,L w ∂renewalClockMeasure)=
      ∑'i,∫⁻w in A i,L w ∂renewalClockMeasure:=by
    rw [←lintegral_iUnion hAM hAD,hAU,Measure.restrict_univ]
  have hRight:(∫⁻w,R w ∂renewalClockMeasure)=
      ∑'i,∫⁻w in A i,R w ∂renewalClockMeasure:=by
    rw [←lintegral_iUnion hAM hAD,hAU,Measure.restrict_univ]
  change (∫⁻w,L w ∂renewalClockMeasure)≤∫⁻w,R w ∂renewalClockMeasure
  rw [hLeft,hRight]
  exact ENNReal.tsum_le_tsum hCell

end Caloric.Actual
