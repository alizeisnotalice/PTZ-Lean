import Caloric.ActualPairSteadyLabels
import Caloric.ActualSteadyJitter

/-! Actual integer-index covariance and literal comparison J using the
physical labelled renewal series. Values on residual endpoints 0 and 1
are harmless Lebesgue-null representatives set to one in the total weight.
Every open residual value is the real physical release density. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset

lemma pairEarlierAge_shift (ω:RenewalSample) (i j:ℤ) (k:ℕ) (t:ℝ) :
    pairEarlierAge (palmShift i ω) j k t=pairEarlierAge ω (j+i) k t := by
  unfold pairEarlierAge
  have h1 := palmOnset_cocycle ω i j
  have h2 := palmOnset_cocycle ω i (j-(k+1:ℕ))
  rw [add_comm i j] at h1
  rw [show i+(j-((k+1:ℕ):ℤ))=j+i-((k+1:ℕ):ℤ) by ring] at h2
  linarith

lemma pairLabelStage_shift (ω:RenewalSample) (i:ℤ) (n:ℕ) :
    ∀ side j t,pairLabelStage (palmShift i ω) n side j t=pairLabelStage ω n side (j+i) t := by
  induction n with
  | zero => intro s j t;rfl
  | succ n ih =>
    intro s j t
    change (if s=false then (1:ℝ≥0∞) else 0)+pairLabelReturn (pairLabelStage (palmShift i ω) n) (palmShift i ω) s j t=
      (if s=false then (1:ℝ≥0∞) else 0)+pairLabelReturn (pairLabelStage ω n) ω s (j+i) t
    apply congrArg (fun q:ℝ≥0∞=>(if s=false then (1:ℝ≥0∞) else 0)+q)
    unfold pairLabelReturn
    apply tsum_congr
    intro k
    apply lintegral_congr
    intro h
    rw [pairEarlierAge_shift,ih,ih,show j-((k+1:ℕ):ℤ)+i=j+i-((k+1:ℕ):ℤ) by ring]

theorem pairLabelSteady_shift (ω:RenewalSample) (i j:ℤ) (side:Bool) (t:ℝ) :
    pairLabelSteady (palmShift i ω) side j t=pairLabelSteady ω side (j+i) t := by
  unfold pairLabelSteady
  simp_rw [pairLabelStage_shift]

/-- Total release weight for the k-th preceding closure (k=0 means
current closure); the null residual endpoints are explicitly fixed. -/
def physicalComparisonWeight (ω:RenewalSample) (k:ℕ) (h:ℝ) : ℝ :=
  if h∈Ioo (0:ℝ) 1 then (pairLabelSteady ω false (-(k:ℤ)) h+
    pairLabelSteady ω true (-(k:ℤ)) h).toReal else 1

lemma physicalComparisonWeight_measurable (k:ℕ) :
    Measurable (fun p:RenewalSample×ℝ=>physicalComparisonWeight p.1 k p.2) := by
  unfold physicalComparisonWeight
  exact Measurable.ite (measurable_snd measurableSet_Ioo)
    (ENNReal.measurable_toReal.comp ((pairLabelSteady_measurable false _).add
      (pairLabelSteady_measurable true _))) measurable_const

theorem physicalComparisonWeight_bounds (ω:RenewalSample) (k:ℕ) (h:ℝ) :
    1≤physicalComparisonWeight ω k h∧physicalComparisonWeight ω k h≤pairCap := by
  have hCap := pairCap_ge_one actual_pairEta_cap_scalar.1
  unfold physicalComparisonWeight
  by_cases hh:h∈Ioo (0:ℝ) 1
  · rw [if_pos hh]
    obtain ⟨h1,h2⟩:=actual_pair_label_sum_cap ω (-(k:ℤ)) hh
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
    have h1' := ENNReal.toReal_mono hfin h1
    have h2' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal (by linarith)] at h2'
    simpa using And.intro h1' h2'
  · rw [if_neg hh]
    exact ⟨le_rfl,hCap⟩

def physicalComparisonJ (r:ℝ) (ω:RenewalSample) : ℝ :=
  actualSteadyComparisonJ physicalComparisonWeight r ω

theorem physicalComparisonJ_bounds {r:ℝ} (hr:0<r) (ω:RenewalSample) :
    exteriorJ r≤physicalComparisonJ r ω ∧ physicalComparisonJ r ω≤pairHi r ∧
      pairLo r-actualExteriorJitter r ω≤physicalComparisonJ r ω :=
  actual_steady_comparison_bounds actual_pairEta_cap_scalar.1 hr _ ω
    (fun k=>(physicalComparisonWeight_measurable k).comp (measurable_const.prodMk measurable_id))
    (fun k h _=>physicalComparisonWeight_bounds ω k h)

theorem physicalComparisonJ_proxy {r:ℝ} (hr:0<r) (ω:RenewalSample) :
    pairPsi (physicalComparisonJ r ω)≤pairProxy r+pairDrift r*actualExteriorJitter r ω :=
  actual_steady_proxy_pointwise actual_pairEta_cap_scalar.1 hr _ ω
    (fun k=>(physicalComparisonWeight_measurable k).comp (measurable_const.prodMk measurable_id))
    (fun k h _=>physicalComparisonWeight_bounds ω k h)

end Caloric.Actual
