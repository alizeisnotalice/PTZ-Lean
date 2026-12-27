import Caloric.ActualFreePointDensityEnvelope
import Caloric.ActualPairOutput

/-! Literal age-wise upper bounds for the actual two labelled outputs.
The short-age estimate is a.e. (appropriate for the Lebesgue density
and entropy integral), obtained by genuine joint Fubini on residual h
and elapsed r. Older returns retain their actual row cap uniformly. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral Finset

lemma actual_joint_short_age_bound : ∀ᵐ r ∂volume,0<r→∀ᵐ h ∂(volume.restrict (Ioo (0:ℝ) 1)),
    pairStay h r≤freeReleaseEnvelope h r∧pairCross h r≤freeReleaseEnvelope h r := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  let P (h r:ℝ) := 0<r→pairStay h r≤freeReleaseEnvelope h r∧pairCross h r≤freeReleaseEnvelope h r
  have hM : MeasurableSet {p:ℝ×ℝ|P p.1 p.2} := by
    classical
    have he:{p:ℝ×ℝ|P p.1 p.2}=({p:ℝ×ℝ|¬0<p.2}∪({p:ℝ×ℝ|pairStay p.1 p.2≤freeReleaseEnvelope p.1 p.2}∩
      {p:ℝ×ℝ|pairCross p.1 p.2≤freeReleaseEnvelope p.1 p.2})):=by
      ext p
      simp only [P,Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff]
      tauto
    rw [he]
    exact (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ×ℝ => (0:ℝ))) measurable_snd).compl.union
      ((measurableSet_le pairStay_measurable freeReleaseEnvelope_measurable).inter
        (measurableSet_le pairCross_measurable freeReleaseEnvelope_measurable))
  have hAE : ∀ᵐ h ∂μ,∀ᵐ r ∂volume,P h r := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with h hh
    have hH := Real.toNNReal_pos.2 hh.1
    have h1 := actual_release_right_small_age pair_points_order pairRightPoint hH
    have h2 := actual_release_left_small_age pair_points_order pairRightPoint hH
    filter_upwards [h1,h2] with r h1 h2
    intro hr
    unfold pairStay pairCross
    rw [Real.coe_toNNReal _ hh.1.le] at h1 h2
    exact ⟨h1 hr,h2 hr⟩
  have hSwap := (Measure.ae_ae_comm hM).mp hAE
  filter_upwards [hSwap] with r hR
  intro hr
  exact hR.mono (fun h hp=>hp hr)

lemma freeReleaseEnvelope_integral {r:ℝ} (hr:0<r) :
    (∫⁻ h in Ioo (0:ℝ) 1,freeReleaseEnvelope h r)=ENNReal.ofReal (2/(π*√r)) := by
  let f (h:ℝ) := (1/(π*√r))*h^(-1/2:ℝ)
  have hF : ∀ h∈Ioo (0:ℝ) 1,freeReleaseEnvelope h r=ENNReal.ofReal (f h) := by
    intro h hh
    unfold freeReleaseEnvelope f
    rw [if_pos ⟨hh.1,hr⟩,show (-1/2:ℝ)= -(1/2:ℝ) by ring,Real.rpow_neg hh.1.le,←sqrt_eq_rpow]
    congr 1;ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hF]
  have hI : IntervalIntegrable f volume 0 1 := by
    unfold f
    exact (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by norm_num : (-1:ℝ)< -1/2)).const_mul _
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hI
  rw [←ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with h hh
    unfold f
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hh.1.le _)),setIntegral_congr_set (Ioo_ae_eq_Ioc : (Ioo (0:ℝ) 1:Set ℝ)=ᵐ[volume] Ioc 0 1),←intervalIntegral.integral_of_le (by norm_num)]
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_rpow (r:=-1/2) (Or.inl (by norm_num))]
  congr 1
  norm_num [Real.zero_rpow]
  ring

lemma actual_current_release_short_age : ∀ᵐ r ∂volume,0<r→∀ (ω:RenewalSample) (side:Bool),
    actualPairOneReleaseOutput ω 0 side r≤ENNReal.ofReal (pairCap*2/(π*√r)) := by
  filter_upwards [actual_joint_short_age_bound] with r hR
  intro hr ω side
  have hA := pairCap_ge_one actual_pairEta_cap_scalar.1
  unfold actualPairOneReleaseOutput
  have hBoth:=hR hr
  have hAEm : ∀ᵐ h ∂(volume.restrict (Ioo (0:ℝ) 1)),
      pairLabelAttempt side false h r*pairLabelSteady ω false 0 h+
      pairLabelAttempt side true h r*pairLabelSteady ω true 0 h≤
        freeReleaseEnvelope h r*ENNReal.ofReal pairCap := by
    filter_upwards [hBoth,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with h hBoth hh
    have hp : ∀ i:Bool,pairLabelAttempt side i h r≤freeReleaseEnvelope h r := by
      intro i
      unfold pairLabelAttempt
      split_ifs
      · exact hBoth.1
      · exact hBoth.2
    exact (add_le_add (mul_le_mul_left (hp false) _) (mul_le_mul_left (hp true) _)).trans (by
      rw [←mul_add]
      exact mul_le_mul_right (actual_pair_label_sum_cap ω 0 hh).2 _)
  apply (lintegral_mono_ae hAEm).trans_eq
  have hMeas:Measurable (fun h:ℝ=>freeReleaseEnvelope h r):=freeReleaseEnvelope_measurable.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const _ hMeas,freeReleaseEnvelope_integral hr,←ENNReal.ofReal_mul (by positivity)]
  congr 1;ring

lemma actualPairOneReleaseOutput_total_bound (ω:RenewalSample) (i:ℤ) (side:Bool) (r:ℝ) :
    actualPairOneReleaseOutput ω i side r≤ENNReal.ofReal pairCap*
      ∫⁻ h in Ioo (0:ℝ) 1,pairTotalAttempt h r := by
  unfold actualPairOneReleaseOutput
  rw [←lintegral_const_mul _ (pairTotalAttempt_partial_measurable r)]
  apply setLIntegral_mono' measurableSet_Ioo
  intro h hh
  have hp : ∀ i:Bool,pairLabelAttempt side i h r≤pairTotalAttempt h r := by
    intro i
    unfold pairLabelAttempt pairTotalAttempt
    split_ifs
    · exact le_self_add
    · exact le_add_self
  apply (add_le_add (mul_le_mul_left (hp false) _) (mul_le_mul_left (hp true) _)).trans
  rw [←mul_add,mul_comm]
  exact mul_le_mul_left (actual_pair_label_sum_cap ω i hh).2 _

lemma actual_received_older_bound (ω:RenewalSample) (side:Bool) {r:ℝ} (hr:0<r) :
    (∑' k:ℕ,actualPairOneReleaseOutput ω (-((k+1:ℕ):ℤ)) side
      (actualPairReceivedAge ω (-((k+1:ℕ):ℤ)) 0 r))≤ENNReal.ofReal pairCap*ENNReal.ofReal pairEta := by
  calc
    _≤∑' k:ℕ,ENNReal.ofReal pairCap*ENNReal.ofReal (olderWindowFluxIntegral k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply (actualPairOneReleaseOutput_total_bound ω _ side _).trans
      apply mul_le_mul_right
      have he : actualPairReceivedAge ω (-((k+1:ℕ):ℤ)) 0 r=pairEarlierAge ω 0 k (-r) := by
        unfold actualPairReceivedAge pairEarlierAge
        rw [zero_sub]
        ring
      rw [he]
      exact pair_earlier_row_bound ω 0 k (by linarith)
    _≤_ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right actual_renewal_eta_sum_bound _

lemma actual_pairCap_identity (he:pairEta<1) : 1+pairCap*pairEta=pairCap := by
  unfold pairCap
  field_simp [ne_of_gt (show 0<1-pairEta by linarith)]
  ring

/-- Literal source bound 1+Aη+2A/(π√r), for both actual endpoint densities
throughout their closed phase. -/
theorem actual_closed_output_short_age : ∀ᵐ r ∂volume,0<r→∀ (ω:RenewalSample) (side:Bool),
    actualPairClosedOutput ω 0 side r≤ENNReal.ofReal (1+pairCap*pairEta+2*pairCap/(π*√r)) := by
  filter_upwards [actual_current_release_short_age] with r hR
  intro hr ω side
  have hC := pairCap_ge_one actual_pairEta_cap_scalar.1
  have he := pairEta_nonneg
  unfold actualPairClosedOutput
  by_cases hc:r∈actualPairClosedAge ω 0
  · rw [if_pos hc,tsum_eq_zero_add' CompleteLattice.summable]
    simp only [Nat.cast_zero,sub_zero]
    have hAge : actualPairReceivedAge ω 0 0 r=r := by unfold actualPairReceivedAge;ring
    rw [hAge]
    have h0 := hR hr ω side
    have hOld := actual_received_older_bound ω side hr
    have hD : (if side=false then (1:ℝ≥0∞) else 0)≤1 := by split_ifs <;> simp
    apply (add_le_add hD (add_le_add h0 (by simpa only [zero_sub] using hOld))).trans_eq
    rw [←ENNReal.ofReal_mul (by linarith :0≤pairCap),←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) (by positivity)]
    congr 1;ring
  · rw [if_neg hc]
    exact zero_le

/-- The two source short-age caps, including the improved age≤b² bound. -/
theorem actual_closed_output_small_caps : ∀ᵐ r ∂volume,0<r→∀ (ω:RenewalSample) (side:Bool),
    (r≤1→actualPairClosedOutput ω 0 side r≤ENNReal.ofReal (2/√r)) ∧
    (r≤pairWidth^2→actualPairClosedOutput ω 0 side r≤ENNReal.ofReal (1/√r)) := by
  filter_upwards [actual_closed_output_short_age] with r hR
  intro hr ω side
  have hA:=actual_pairEta_cap_scalar
  have hP:=Real.pi_gt_three
  have hC:=pairCap_ge_one hA.1
  have hJ:=hR hr ω side
  rw [actual_pairCap_identity hA.1] at hJ
  have hInv : 2*pairCap/π<2*(101/100:ℝ)/3 := by
    apply (div_lt_div_iff₀ pi_pos (by norm_num)).2
    nlinarith
  constructor
  · intro h
    apply hJ.trans
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (sqrt_pos.2 hr)).2
    have hS : √r≤1 := by simpa using Real.sqrt_le_sqrt h
    have hM : pairCap*√r≤101/100 := (mul_le_mul_of_nonneg_left hS (by linarith)).trans (by simpa using hA.2.le)
    have he : (pairCap+2*pairCap/(π*√r))*√r=pairCap*√r+2*pairCap/π := by
      field_simp [pi_pos.ne',ne_of_gt (sqrt_pos.2 hr)] <;> ring
    rw [he]
    linarith
  · intro h
    apply hJ.trans
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (sqrt_pos.2 hr)).2
    have hb:0<pairWidth := by norm_num [pairWidth]
    have hS : √r≤pairWidth := by simpa [sqrt_sq hb.le] using Real.sqrt_le_sqrt h
    have hM : pairCap*√r≤(101/100:ℝ)*pairWidth :=
      (mul_le_mul_of_nonneg_left hS (by linarith)).trans (mul_le_mul_of_nonneg_right hA.2.le hb.le)
    have he : (pairCap+2*pairCap/(π*√r))*√r=pairCap*√r+2*pairCap/π := by
      field_simp [pi_pos.ne',ne_of_gt (sqrt_pos.2 hr)] <;> ring
    rw [he]
    norm_num [pairWidth] at hM
    linarith

end Caloric.Actual
