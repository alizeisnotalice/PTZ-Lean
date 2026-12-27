import Caloric.ActualPairAgeFinish
import Caloric.ActualPairErrorTransport
import Caloric.ActualEntropyRanges

/-! The middle-age entropy comparison on the actual steady densities.
The only signed correction is the true transported comparison error;
all scalar derivative bounds hold over the actual range. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Real Finset

def actualClosedPairEntropy (ω:RenewalSample) (j:ℤ) (r:ℝ) : ℝ :=
  scalarEntropy (actualPairClosedOutput ω j false r).toReal+
    scalarEntropy (actualPairClosedOutput ω j true r).toReal

def actualClosedComparisonEntropy (ω:RenewalSample) (j:ℤ) (r:ℝ) : ℝ :=
  scalarEntropy (actualPairClosedComparison ω j false r).toReal+
    scalarEntropy (actualPairClosedComparison ω j true r).toReal

lemma actualClosedPairEntropy_measurable (j:ℤ) : Measurable (fun p:RenewalSample×ℝ=>actualClosedPairEntropy p.1 j p.2) := by
  have hM : Measurable scalarEntropy := Real.continuous_mul_log.measurable
  exact (hM.comp (ENNReal.measurable_toReal.comp (actualPairClosedOutput_measurable j false))).add
    (hM.comp (ENNReal.measurable_toReal.comp (actualPairClosedOutput_measurable j true)))

lemma actualClosedPairError_measurable (j:ℤ) : Measurable (fun p:RenewalSample×ℝ=>actualClosedPairError p.1 j p.2) := by
  unfold actualClosedPairError pairOutputError
  exact (((actualPairClosedOutput_measurable j false).sub (actualPairClosedComparison_measurable j false)).add
    ((actualPairClosedComparison_measurable j false).sub (actualPairClosedOutput_measurable j false))).add
    (((actualPairClosedOutput_measurable j true).sub (actualPairClosedComparison_measurable j true)).add
    ((actualPairClosedComparison_measurable j true).sub (actualPairClosedOutput_measurable j true)))

lemma pairOutputError_toReal_eq {f g:ℝ≥0∞} (hf:f≠⊤) (hg:g≠⊤) :
    (pairOutputError f g).toReal=|f.toReal-g.toReal| := by
  unfold pairOutputError
  rcases le_total f g with h|h
  · rw [tsub_eq_zero_of_le h,zero_add,ENNReal.toReal_sub_of_le h hg,abs_of_nonpos]
    · ring
    · exact sub_nonpos.2 (ENNReal.toReal_mono hg h)
  · rw [tsub_eq_zero_of_le h,add_zero,ENNReal.toReal_sub_of_le h hf,abs_of_nonneg]
    exact sub_nonneg.2 (ENNReal.toReal_mono hf h)

lemma pairOutputError_ne_top {f g:ℝ≥0∞} (hf:f≠⊤) (hg:g≠⊤) : pairOutputError f g≠⊤ := by
  unfold pairOutputError
  exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hf tsub_le_self,ne_top_of_le_ne_top hg tsub_le_self⟩

lemma actual_medium_closed (ω:RenewalSample) {r:ℝ} (hr:r∈Ioo (pairWidth^2) 25) : r∈actualPairClosedAge ω 0 := by
  change 0<r∧r<renewalGap ω 0-1
  exact ⟨(sq_pos_of_pos (by norm_num [pairWidth] :0<pairWidth)).trans hr.1,by linarith [renewalGap_ge ω 0,hr.2]⟩

lemma actual_pair_output_medium_caps : ∀ᵐ r ∂volume, r∈Ioo (pairWidth^2) 25→∀ω:RenewalSample,∀ side:Bool,
    ENNReal.ofReal (1/100000:ℝ)≤actualPairClosedOutput ω 0 side r∧
      actualPairClosedOutput ω 0 side r≤ENNReal.ofReal (2^19:ℝ) := by
  filter_upwards [actual_closed_output_small_caps] with r hR
  intro hr ω side
  have hCl:=actual_medium_closed ω hr
  have hW:0<pairWidth := by norm_num [pairWidth]
  refine ⟨(ENNReal.ofReal_le_ofReal (lowerExteriorMass_at_least hCl.1 hr.2.le)).trans
    (actual_closed_label_lower ω side hCl),?_⟩
  by_cases h:r≤1
  · apply ((hR hCl.1 ω side).1 h).trans
    apply ENNReal.ofReal_le_ofReal
    have hb:pairWidth≤√r := by simpa [sqrt_sq hW.le] using sqrt_le_sqrt hr.1.le
    exact (div_le_div_of_nonneg_left (by norm_num) hW hb).trans_eq (by norm_num [pairWidth])
  · exact (actual_closed_output_late_cap ω side (le_of_not_ge h)).trans (by norm_num)

lemma actual_medium_comparison_bounds (ω:RenewalSample) {r:ℝ} (hr:r∈Ioo (pairWidth^2) 25) (side:Bool) :
    ENNReal.ofReal (1/100000:ℝ)≤actualPairClosedComparison ω 0 side r∧
      actualPairClosedComparison ω 0 side r≤ENNReal.ofReal (2^19:ℝ) :=
  ⟨actual_comparison_medium_lower ω (actual_medium_closed ω hr) hr.2.le side,
    actual_comparison_medium_upper ω (actual_medium_closed ω hr) hr.1.le side⟩

lemma real_medium_range {u:ℝ≥0∞} (h:ENNReal.ofReal (1/100000:ℝ)≤u∧u≤ENNReal.ofReal (2^19:ℝ)) :
    u≠⊤∧u.toReal∈Icc (1/100000:ℝ) (2^19) := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2
  exact ⟨hfin,by
    have hl:=ENNReal.toReal_mono hfin h.1
    have hu:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2
    norm_num at hl hu ⊢;exact ⟨hl,hu⟩⟩

lemma actual_comparison_entropy_eq (ω:RenewalSample) {r:ℝ} (hr:r∈actualPairClosedAge ω 0) :
    actualClosedComparisonEntropy ω 0 r=pairPsi (physicalComparisonJ r ω) := by
  obtain ⟨h1,h2⟩:=actual_closed_comparison_pair ω hr
  have hJ := (exteriorJ_pos hr.1).le.trans (physicalComparisonJ_bounds hr.1 ω).1
  unfold actualClosedComparisonEntropy pairPsi scalarEntropy
  rw [h1,h2,ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_ofReal hJ]

/-- The complete literal middle-age signed pointwise bound, almost
every elapsed time and every actual renewal sample. The remaining
integration uses the genuine probability law of this sample. -/
theorem actual_medium_entropy_pointwise : ∀ᵐ r ∂volume,r∈Ioo (pairWidth^2) 25→∀ω:RenewalSample,
    actualClosedPairEntropy ω 0 r≤pairProxy r+pairDrift r*actualExteriorJitter r ω+
      15*(actualClosedPairError ω 0 r).toReal := by
  filter_upwards [actual_pair_output_medium_caps] with r hR
  intro hr ω
  have hCl:=actual_medium_closed ω hr
  let F := actualPairClosedOutput ω 0 false r
  let R := actualPairClosedOutput ω 0 true r
  let G := actualPairClosedComparison ω 0 false r
  let H := actualPairClosedComparison ω 0 true r
  obtain ⟨hF,hFr⟩:=real_medium_range (hR hr ω false)
  obtain ⟨hRfin,hRr⟩:=real_medium_range (hR hr ω true)
  obtain ⟨hG,hGr⟩:=real_medium_range (actual_medium_comparison_bounds ω hr false)
  obtain ⟨hH,hHr⟩:=real_medium_range (actual_medium_comparison_bounds ω hr true)
  have h1 := actual_entropy_medium_lipschitz hFr hGr
  have h2 := actual_entropy_medium_lipschitz hRr hHr
  have hErr : (actualClosedPairError ω 0 r).toReal=|F.toReal-G.toReal|+|R.toReal-H.toReal| := by
    unfold actualClosedPairError
    rw [ENNReal.toReal_add (pairOutputError_ne_top hF hG) (pairOutputError_ne_top hRfin hH),
      pairOutputError_toReal_eq hF hG,pairOutputError_toReal_eq hRfin hH]
  have hComp := actual_comparison_entropy_eq ω hCl
  have hProxy := physicalComparisonJ_proxy hCl.1 ω
  unfold actualClosedPairEntropy
  unfold actualClosedComparisonEntropy at hComp
  rw [hErr]
  change scalarEntropy F.toReal+scalarEntropy R.toReal≤_
  linarith [le_trans (le_abs_self _) h1,le_trans (le_abs_self _) h2]

end Caloric.Actual
