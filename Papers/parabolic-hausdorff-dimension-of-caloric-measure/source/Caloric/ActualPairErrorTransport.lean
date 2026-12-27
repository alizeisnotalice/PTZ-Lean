import Caloric.ActualPairErrorResponse
import Caloric.ActualRenewalTransport

/-! Actual receiving-cycle L1 comparison error and true Palm transport.
The receiving closed intervals are disjoint physical elapsed-time
intervals for a fixed source release. Thus the previous total error
bound dominates the entire row, and true stationary mass transport
turns it into the expected receiving-cycle bound. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Function
set_option maxHeartbeats 600000

def actualClosedPairError (ω:RenewalSample) (j:ℤ) (r:ℝ) : ℝ≥0∞ :=
  pairOutputError (actualPairClosedOutput ω j false r) (actualPairClosedComparison ω j false r)+
  pairOutputError (actualPairClosedOutput ω j true r) (actualPairClosedComparison ω j true r)

theorem actual_closed_pair_error_bound (ω:RenewalSample) (j:ℤ) {r:ℝ}
    (hr:r∈actualPairClosedAge ω j) :
    actualClosedPairError ω j r≤∑' k:ℕ,
      actualWeightedReleaseError ω (j-(k:ℤ)) (actualPairReceivedAge ω (j-(k:ℤ)) j r) := by
  unfold actualClosedPairError actualPairClosedOutput actualPairClosedComparison
  simp only [if_pos hr,if_pos rfl,if_true,if_neg (by decide : true≠false),zero_add]
  rw [pairOutputError_add_same _ _ 1 (by norm_num)]
  apply (add_le_add (pairOutputError_tsum_le _ _) (pairOutputError_tsum_le _ _)).trans
  rw [←ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum (fun k=>actualOneReleaseError_bound ω _ _)

def actualPairErrorTransfer (ω:RenewalSample) (i j:ℤ) : ℝ≥0∞ :=
  ∫⁻ r in actualPairClosedAge ω j,actualWeightedReleaseError ω i (actualPairReceivedAge ω i j r)

lemma actualPairErrorTransfer_measurable (i j:ℤ) :
    Measurable (fun ω=>actualPairErrorTransfer ω i j) := by
  let E : Set (RenewalSample×ℝ) := {p|p.2∈actualPairClosedAge p.1 j}
  let Q:RenewalSample×ℝ→RenewalSample×ℝ:=fun p=>(p.1,actualPairReceivedAge p.1 i j p.2)
  have hQ:Measurable Q:=measurable_fst.prodMk (actualPairReceivedAge_measurable i j)
  let F:RenewalSample×ℝ→ℝ≥0∞:=(fun p=>actualWeightedReleaseError p.1 i p.2)∘Q
  have hM:Measurable F:=(actualWeightedReleaseError_measurable i).comp hQ
  have hE : MeasurableSet E := actualPairClosedAge_measurable j
  have hG := (hM.indicator hE).lintegral_prod_right' (ν:=volume)
  unfold actualPairErrorTransfer
  have he (ω:RenewalSample) : (∫⁻r,E.indicator F (ω,r))=
      ∫⁻r in actualPairClosedAge ω j,actualWeightedReleaseError ω i (actualPairReceivedAge ω i j r) := by
    have hh : (fun r:ℝ=>E.indicator F (ω,r))=(actualPairClosedAge ω j).indicator
        (fun r=>actualWeightedReleaseError ω i (actualPairReceivedAge ω i j r)) := by
      funext r
      simp [E,F,Q,Set.indicator]
    rw [hh,lintegral_indicator (show MeasurableSet (actualPairClosedAge ω j) from measurableSet_Ioo)]
  simp_rw [he] at hG
  exact hG

lemma actualPairErrorTransfer_shift (ω:RenewalSample) (k i j:ℤ) :
    actualPairErrorTransfer (palmShift k ω) i j=actualPairErrorTransfer ω (i+k) (j+k) := by
  unfold actualPairErrorTransfer actualPairClosedAge
  rw [renewalGap_shift]
  simp_rw [actualPairReceivedAge_shift,actualWeightedReleaseError_shift]

def physicalReceivingInterval (ω:RenewalSample) (i j:ℤ) : Set ℝ :=
  Ioo (palmOnset ω j-palmOnset ω i) (palmOnset ω (j+1)-palmOnset ω i-1)

lemma physicalReceivingInterval_disjoint (ω:RenewalSample) (i:ℤ) :
    Pairwise (Disjoint on physicalReceivingInterval ω i) := by
  intro j k hjk
  apply Set.disjoint_left.2
  intro r hj hk
  rcases lt_or_gt_of_ne hjk with h|h
  · have hN : j+1≤k := by omega
    have hS := (palmOnset_strictMono ω).monotone hN
    unfold physicalReceivingInterval at hj hk
    linarith [hj.2,hk.1]
  · have hN : k+1≤j := by omega
    have hS := (palmOnset_strictMono ω).monotone hN
    unfold physicalReceivingInterval at hj hk
    linarith [hk.2,hj.1]

lemma actualPairErrorTransfer_physical (ω:RenewalSample) (i j:ℤ) :
    actualPairErrorTransfer ω i j=
      ∫⁻ u in physicalReceivingInterval ω i j,actualWeightedReleaseError ω i u := by
  let d := palmOnset ω j-palmOnset ω i
  let Q:ℝ→RenewalSample×ℝ:=fun r=>(ω,r)
  have hQ:Measurable Q:=measurable_const.prodMk measurable_id
  let f:ℝ→ℝ≥0∞:=(fun p=>actualWeightedReleaseError p.1 i p.2)∘Q
  have hP := measurePreserving_add_left (volume:Measure ℝ) d
  have hM:Measurable f:=(actualWeightedReleaseError_measurable i).comp hQ
  have hpre : (fun r:ℝ=>d+r) ⁻¹' physicalReceivingInterval ω i j=actualPairClosedAge ω j := by
    ext r
    unfold d physicalReceivingInterval actualPairClosedAge
    simp only [Set.mem_preimage,Set.mem_Ioo]
    have hs := palmOnset_succ ω j
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  unfold actualPairErrorTransfer actualPairReceivedAge
  change (∫⁻ r in actualPairClosedAge ω j,f (r+palmOnset ω j-palmOnset ω i))=_
  have he (r:ℝ) : r+palmOnset ω j-palmOnset ω i=d+r := by unfold d;ring
  simp_rw [he]
  rw [←hpre,←lintegral_map hM hP.measurable,←Measure.restrict_map hP.measurable (show MeasurableSet (physicalReceivingInterval ω i j) from measurableSet_Ioo),hP.map_eq]
  rfl

lemma actual_pair_error_transfer_row (ω:RenewalSample) (i:ℤ) :
    (∑' j:ℤ,actualPairErrorTransfer ω i j)≤ENNReal.ofReal (2*pairCap*pairWidth/√π) := by
  simp_rw [actualPairErrorTransfer_physical]
  have hI:=lintegral_iUnion (μ:=volume) (s:=physicalReceivingInterval ω i)
    (fun _=>measurableSet_Ioo) (physicalReceivingInterval_disjoint ω i) (actualWeightedReleaseError ω i)
  rw [←hI]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (actual_weighted_release_error_mass ω i)

lemma actual_closed_pair_error_cycle (ω:RenewalSample) (j:ℤ) :
    (∫⁻r in actualPairClosedAge ω j,actualClosedPairError ω j r)≤
      ∑'i:ℤ,actualPairErrorTransfer ω i j := by
  apply (setLIntegral_mono' measurableSet_Ioo (g:=fun r=>∑'k:ℕ,
    actualWeightedReleaseError ω (j-(k:ℤ)) (actualPairReceivedAge ω (j-(k:ℤ)) j r))
    (fun r hr=>actual_closed_pair_error_bound ω j hr)).trans
  rw [lintegral_tsum]
  · change (∑'k:ℕ,actualPairErrorTransfer ω (j-(k:ℤ)) j)≤_
    exact tsum_comp_le_tsum_of_injective (f:=fun k:ℕ=>j-(k:ℤ)) (by intro a b h;change j-(a:ℤ)=j-(b:ℤ) at h;exact_mod_cast (by omega : (a:ℤ)=(b:ℤ))) (fun i:ℤ=>actualPairErrorTransfer ω i j)
  · intro k
    let Q:ℝ→RenewalSample×ℝ:=fun r=>(ω,r)
    have hQ:Measurable Q:=measurable_const.prodMk measurable_id
    let J:RenewalSample×ℝ→RenewalSample×ℝ:=fun p=>(p.1,actualPairReceivedAge p.1 (j-(k:ℤ)) j p.2)
    have hJ:Measurable J:=measurable_fst.prodMk (actualPairReceivedAge_measurable (j-(k:ℤ)) j)
    let V:RenewalSample×ℝ→ℝ≥0∞:=fun p=>actualWeightedReleaseError p.1 (j-(k:ℤ)) p.2
    have hV:Measurable V:=actualWeightedReleaseError_measurable _
    exact ((hV.comp hJ).comp hQ).aemeasurable

/-- Literal expected receiving-cycle discrepancy ≤2Ab/√π, from actual
physical row mass and actual Palm transport. -/
theorem actual_pair_expected_cycle_error :
    (∫⁻ω,∫⁻r in actualPairClosedAge ω 0,actualClosedPairError ω 0 r ∂volume ∂renewalPalm)≤
      ENNReal.ofReal (2*pairCap*pairWidth/√π) := by
  calc
    _≤∫⁻ω,∑' i:ℤ,actualPairErrorTransfer ω i 0 ∂renewalPalm :=
      lintegral_mono fun ω=>actual_closed_pair_error_cycle ω 0
    _=∫⁻ω,∑'j:ℤ,actualPairErrorTransfer ω 0 j ∂renewalPalm :=
      (renewal_palm_mass_transport actualPairErrorTransfer actualPairErrorTransfer_measurable
        actualPairErrorTransfer_shift).symm
    _≤∫⁻_ω:RenewalSample,ENNReal.ofReal (2*pairCap*pairWidth/√π) ∂renewalPalm :=
      lintegral_mono fun ω=>actual_pair_error_transfer_row ω 0
    _=_ := by rw [lintegral_const,measure_univ,mul_one]

end Caloric.Actual
