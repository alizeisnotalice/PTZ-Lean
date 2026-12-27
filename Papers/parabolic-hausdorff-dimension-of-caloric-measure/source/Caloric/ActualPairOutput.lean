import Caloric.ActualPairSteadyCovariance
import Caloric.ActualPositiveErrorTools

/-! Actual steady response in a receiving closed phase.  For every source
window i≤j the physical delay is r+onset_j−onset_i. Its actual release
weight is the label-by-label increasing renewal series, with direct input
one at the right. The comparison substitutes the identical B_h on both
output labels without changing any release time or release weight. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset

lemma pairStay_zero_nonpos (h:ℝ) {r:ℝ} (hr:r≤0) : pairStay h r=0 := by
  unfold pairStay
  rw [releaseRightFlux_split pair_points_order,sub_self,exteriorReleaseFlux_zero_nonpos _ _ hr]
  -- The clipped interior kernel is pointwise zero for nonpositive ages,
  -- including h=0, so this is not merely an a.e. positive-h assertion.
  have h0 : pocketReleaseRightFlux pairLeftPoint pairRightPoint pairRightPoint h.toNNReal r=0 := by
    unfold pocketReleaseRightFlux pocketRightSafe pocketDensityEnvelope
    simp [not_lt.2 hr]
  simp [h0]

lemma pairCross_zero_nonpos (h:ℝ) {r:ℝ} (hr:r≤0) : pairCross h r=0 := by
  unfold pairCross
  rw [releaseLeftFlux_split pair_points_order,exteriorReleaseFlux_zero_nonpos _ _ hr]
  have h0 : pocketReleaseLeftFlux pairLeftPoint pairRightPoint pairRightPoint h.toNNReal r=0 := by
    unfold pocketReleaseLeftFlux pocketLeftSafe pocketDensityEnvelope
    simp [not_lt.2 hr]
  simp [h0]

def actualPairOneReleaseOutput (ω:RenewalSample) (i:ℤ) (side:Bool) (r:ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioo (0:ℝ) 1,pairLabelAttempt side false h r*pairLabelSteady ω false i h+
    pairLabelAttempt side true h r*pairLabelSteady ω true i h

def actualPairOneReleaseComparison (ω:RenewalSample) (i:ℤ) (r:ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioo (0:ℝ) 1,exteriorReleaseFlux h r 0*
    (pairLabelSteady ω false i h+pairLabelSteady ω true i h)

def actualPairClosedAge (ω:RenewalSample) (j:ℤ) := Ioo (0:ℝ) (renewalGap ω j-1)

def actualPairReceivedAge (ω:RenewalSample) (i j:ℤ) (r:ℝ) :=
  r+palmOnset ω j-palmOnset ω i

def actualPairClosedOutput (ω:RenewalSample) (j:ℤ) (side:Bool) (r:ℝ) : ℝ≥0∞ :=
  if r∈actualPairClosedAge ω j then (if side=false then 1 else 0)+
    ∑' k:ℕ,actualPairOneReleaseOutput ω (j-(k:ℤ)) side (actualPairReceivedAge ω (j-(k:ℤ)) j r) else 0

def actualPairClosedComparison (ω:RenewalSample) (j:ℤ) (side:Bool) (r:ℝ) : ℝ≥0∞ :=
  if r∈actualPairClosedAge ω j then (if side=false then 1 else 0)+
    ∑' k:ℕ,actualPairOneReleaseComparison ω (j-(k:ℤ)) (actualPairReceivedAge ω (j-(k:ℤ)) j r) else 0

lemma actualPairOneReleaseOutput_measurable (i:ℤ) (side:Bool) :
    Measurable (fun p:RenewalSample×ℝ=>actualPairOneReleaseOutput p.1 i side p.2) := by
  let F (p:(RenewalSample×ℝ)×ℝ) := (p.2,p.1.2)
  let G (p:(RenewalSample×ℝ)×ℝ) := (p.1.1,p.2)
  have hF:Measurable F := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hG:Measurable G := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  unfold actualPairOneReleaseOutput
  exact ((((pairLabelAttempt_measurable side false).comp hF).mul ((pairLabelSteady_measurable false i).comp hG)).add
    (((pairLabelAttempt_measurable side true).comp hF).mul ((pairLabelSteady_measurable true i).comp hG))).lintegral_prod_right'

lemma exteriorReleaseFlux_joint_measurable : Measurable (fun p:ℝ×ℝ=>exteriorReleaseFlux p.1 p.2 0) := by
  let F (w:(ℝ×ℝ)×ℝ) := ENNReal.ofReal (releaseGaussian w.1.1 (w.2+0))*ENNReal.ofReal (rayDensity w.2 w.1.2)
  have hF : Measurable F := by
    unfold F
    exact (ENNReal.measurable_ofReal.comp (by unfold releaseGaussian;fun_prop)).mul
      (joint_rayDensity_measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  unfold exteriorReleaseFlux
  exact hF.lintegral_prod_right'

lemma actualPairOneReleaseComparison_measurable (i:ℤ) :
    Measurable (fun p:RenewalSample×ℝ=>actualPairOneReleaseComparison p.1 i p.2) := by
  let F (p:(RenewalSample×ℝ)×ℝ) := (p.2,p.1.2)
  let G (p:(RenewalSample×ℝ)×ℝ) := (p.1.1,p.2)
  have hF:Measurable F := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hG:Measurable G := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  unfold actualPairOneReleaseComparison
  exact (exteriorReleaseFlux_joint_measurable.comp hF |>.mul
    (((pairLabelSteady_measurable false i).add (pairLabelSteady_measurable true i)).comp hG)).lintegral_prod_right'

lemma actualPairReceivedAge_measurable (i j:ℤ) :
    Measurable (fun p:RenewalSample×ℝ=>actualPairReceivedAge p.1 i j p.2) := by
  unfold actualPairReceivedAge
  exact (measurable_snd.add ((palmOnset_measurable j).comp measurable_fst)).sub
    ((palmOnset_measurable i).comp measurable_fst)

lemma actualPairClosedAge_measurable (j:ℤ) :
    MeasurableSet {p:RenewalSample×ℝ|p.2∈actualPairClosedAge p.1 j} := by
  change MeasurableSet ({p:RenewalSample×ℝ| 0<p.2}∩{p:RenewalSample×ℝ|p.2<renewalGap p.1 j-1})
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (((renewalGap_measurable j).comp measurable_fst).sub_const 1))

lemma actualPairClosedOutput_measurable (j:ℤ) (side:Bool) :
    Measurable (fun p:RenewalSample×ℝ=>actualPairClosedOutput p.1 j side p.2) := by
  unfold actualPairClosedOutput
  apply Measurable.ite (actualPairClosedAge_measurable j) _ measurable_const
  apply measurable_const.add
  apply Measurable.tsum
  intro k
  let F(p:RenewalSample×ℝ):RenewalSample×ℝ:=(p.1,actualPairReceivedAge p.1 (j-(k:ℤ)) j p.2)
  have hF:Measurable F := measurable_fst.prodMk (actualPairReceivedAge_measurable (j-(k:ℤ)) j)
  change Measurable ((fun p:RenewalSample×ℝ=>actualPairOneReleaseOutput p.1 (j-(k:ℤ)) side p.2)∘F)
  exact (actualPairOneReleaseOutput_measurable (j-(k:ℤ)) side).comp hF

lemma actualPairClosedComparison_measurable (j:ℤ) (side:Bool) :
    Measurable (fun p:RenewalSample×ℝ=>actualPairClosedComparison p.1 j side p.2) := by
  unfold actualPairClosedComparison
  apply Measurable.ite (actualPairClosedAge_measurable j) _ measurable_const
  apply measurable_const.add
  apply Measurable.tsum
  intro k
  let F(p:RenewalSample×ℝ):RenewalSample×ℝ:=(p.1,actualPairReceivedAge p.1 (j-(k:ℤ)) j p.2)
  have hF:Measurable F := measurable_fst.prodMk (actualPairReceivedAge_measurable (j-(k:ℤ)) j)
  change Measurable ((fun p:RenewalSample×ℝ=>actualPairOneReleaseComparison p.1 (j-(k:ℤ)) p.2)∘F)
  exact (actualPairOneReleaseComparison_measurable (j-(k:ℤ))).comp hF

lemma actualPairReceivedAge_shift (ω:RenewalSample) (k i j:ℤ) (r:ℝ) :
    actualPairReceivedAge (palmShift k ω) i j r=actualPairReceivedAge ω (i+k) (j+k) r := by
  unfold actualPairReceivedAge
  have h1 := palmOnset_cocycle ω k j
  have h2 := palmOnset_cocycle ω k i
  rw [add_comm k j] at h1
  rw [add_comm k i] at h2
  linarith

lemma actualPairOneReleaseOutput_shift (ω:RenewalSample) (k i:ℤ) (side:Bool) (r:ℝ) :
    actualPairOneReleaseOutput (palmShift k ω) i side r=actualPairOneReleaseOutput ω (i+k) side r := by
  unfold actualPairOneReleaseOutput
  simp_rw [pairLabelSteady_shift]

lemma actualPairOneReleaseComparison_shift (ω:RenewalSample) (k i:ℤ) (r:ℝ) :
    actualPairOneReleaseComparison (palmShift k ω) i r=actualPairOneReleaseComparison ω (i+k) r := by
  unfold actualPairOneReleaseComparison
  simp_rw [pairLabelSteady_shift]

lemma actualPairReceivedAge_zero (ω:RenewalSample) (k:ℕ) (r:ℝ) :
    actualPairReceivedAge ω (-(k:ℤ)) 0 r=r+(k:ℝ)*pairSpacing+olderPalmExcess ω k := by
  unfold actualPairReceivedAge
  rw [palmOnset_zero]
  linarith [olderPalmExcess_exact ω k]

lemma one_release_comparison_weight {r:ℝ} (hr:0<r) (ω:RenewalSample) (k:ℕ) :
    actualPairOneReleaseComparison ω (-(k:ℤ)) (actualPairReceivedAge ω (-(k:ℤ)) 0 r)=
      ENNReal.ofReal (steadyExteriorResponse physicalComparisonWeight r ω k) := by
  rw [actualPairReceivedAge_zero]
  let t := r+(k:ℝ)*pairSpacing+olderPalmExcess ω k
  have ht:0<t := actual_older_age_pos hr ω k
  unfold actualPairOneReleaseComparison steadyExteriorResponse
  have hF : ∀ h∈Ioo (0:ℝ) 1,exteriorReleaseFlux h t 0*
      (pairLabelSteady ω false (-(k:ℤ)) h+pairLabelSteady ω true (-(k:ℤ)) h)=
      ENNReal.ofReal (physicalComparisonWeight ω k h*exteriorB h t) := by
    intro h hh
    have h0 : 0<h.toNNReal := Real.toNNReal_pos.2 hh.1
    have hFin : pairLabelSteady ω false (-(k:ℤ)) h+pairLabelSteady ω true (-(k:ℤ)) h≠⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (actual_pair_label_sum_cap ω _ hh).2
    have he := exteriorReleaseFlux_adjacent h0 ht
    rw [Real.coe_toNNReal _ hh.1.le] at he
    have hW : physicalComparisonWeight ω k h=(pairLabelSteady ω false (-(k:ℤ)) h+pairLabelSteady ω true (-(k:ℤ)) h).toReal := by
      simp [physicalComparisonWeight,hh]
    rw [he,hW,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hFin,mul_comm]
  change (∫⁻ h in Ioo 0 1,exteriorReleaseFlux h t 0*(pairLabelSteady ω false (-(k:ℤ)) h+pairLabelSteady ω true (-(k:ℤ)) h))=
    ENNReal.ofReal (∫ h in 0..1,physicalComparisonWeight ω k h*exteriorB h t)
  rw [setLIntegral_congr_fun measurableSet_Ioo hF]
  have hI := exterior_weighted_integrable (pairCap_ge_one actual_pairEta_cap_scalar.1) ht
    ((physicalComparisonWeight_measurable k).comp (measurable_const.prodMk measurable_id))
    (fun h _=>physicalComparisonWeight_bounds ω k h)
  have hInt : IntegrableOn (fun h=>physicalComparisonWeight ω k h*exteriorB h t) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hI
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    exact mul_nonneg (zero_le_one.trans (physicalComparisonWeight_bounds ω k h).1) (exteriorB_nonneg hh.1.le ht)),
    setIntegral_congr_set (Ioo_ae_eq_Ioc : (Ioo (0:ℝ) 1:Set ℝ)=ᵐ[volume] Ioc 0 1),
    ←intervalIntegral.integral_of_le (by norm_num)]

/-- The exact comparison pair (1+J,J) with J the actual Palm weighted
response, not an independently chosen variable. -/
theorem actual_closed_comparison_pair {r:ℝ} (ω:RenewalSample) (hr:r∈actualPairClosedAge ω 0) :
    actualPairClosedComparison ω 0 false r=ENNReal.ofReal (1+physicalComparisonJ r ω) ∧
    actualPairClosedComparison ω 0 true r=ENNReal.ofReal (physicalComparisonJ r ω) := by
  have hR:0<r := hr.1
  have hA := pairCap_ge_one actual_pairEta_cap_scalar.1
  have hs := actual_older_release_summable hA hR physicalComparisonWeight ω
    (fun k=>(physicalComparisonWeight_measurable k).comp (measurable_const.prodMk measurable_id))
    (fun k h _=>physicalComparisonWeight_bounds ω k h)
  have hN (k:ℕ) : 0≤steadyExteriorResponse physicalComparisonWeight r ω k :=
    (exteriorJ_pos (actual_older_age_pos hR ω k)).le.trans
      (exterior_weighted_bounds hA (actual_older_age_pos hR ω k)
        ((physicalComparisonWeight_measurable k).comp (measurable_const.prodMk measurable_id))
        (fun h _=>physicalComparisonWeight_bounds ω k h)).1
  have he : (∑' k:ℕ,actualPairOneReleaseComparison ω (0-(k:ℤ)) (actualPairReceivedAge ω (0-(k:ℤ)) 0 r))=
      ENNReal.ofReal (physicalComparisonJ r ω) := by
    simp_rw [zero_sub,one_release_comparison_weight hR]
    rw [tsum_eq_zero_add' CompleteLattice.summable,←ENNReal.ofReal_tsum_of_nonneg (fun k=>hN (k+1)) hs]
    unfold physicalComparisonJ actualSteadyComparisonJ
    rw [←ENNReal.ofReal_add (hN 0) (tsum_nonneg fun k=>hN (k+1))]
  simp only [actualPairClosedComparison,if_pos hr,if_true,if_neg (by decide : true≠false),zero_add,he]
  rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) (by
    have := (physicalComparisonJ_bounds hR ω).1;exact (exteriorJ_pos hR).le.trans this)]
  simp

end Caloric.Actual
