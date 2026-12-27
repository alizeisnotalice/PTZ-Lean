import Caloric.ActualPairOutput
import Caloric.ActualTwoMixtureError
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The true one-release discrepancy is transported using the actual
labelled renewal weight. This computes the error before any receiving
window selection, so the same L1 budget survives restriction to each
physical closed phase. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset
set_option maxHeartbeats 600000

def pairReleaseError (h r:ℝ) : ℝ≥0∞ :=
  pairOutputError (pairStay h r) (exteriorReleaseFlux h r 0)+
    pairOutputError (pairCross h r) (exteriorReleaseFlux h r 0)

lemma pairReleaseError_measurable : Measurable (fun p:ℝ×ℝ=>pairReleaseError p.1 p.2) := by
  unfold pairReleaseError pairOutputError
  exact ((pairStay_measurable.sub exteriorReleaseFlux_joint_measurable).add
    (exteriorReleaseFlux_joint_measurable.sub pairStay_measurable)).add
    ((pairCross_measurable.sub exteriorReleaseFlux_joint_measurable).add
      (exteriorReleaseFlux_joint_measurable.sub pairCross_measurable))

lemma pairReleaseError_mass {h:ℝ} (hh:0<h) :
    (∫⁻ r,pairReleaseError h r)≤ENNReal.ofReal (pairWidth/(√π*√h)) := by
  have h0:=Real.toNNReal_pos.2 hh
  have h := actual_release_pair_comparison_error pair_points_order h0
  rw [pair_points_distance,Real.coe_toNNReal _ hh.le] at h
  unfold pairReleaseError pairStay pairCross
  apply h.trans_eq
  rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  rw [sqrt_mul (by positivity : (0:ℝ)≤4*π),sqrt_mul (by norm_num : (0:ℝ)≤4) π]
  norm_num
  field_simp [ne_of_gt (sqrt_pos.2 pi_pos),ne_of_gt (sqrt_pos.2 hh)]

lemma pairReleaseError_zero_nonpos (h:ℝ) {r:ℝ} (hr:r≤0) : pairReleaseError h r=0 := by
  unfold pairReleaseError
  rw [pairStay_zero_nonpos _ hr,pairCross_zero_nonpos _ hr,exteriorReleaseFlux_zero_nonpos _ _ hr]
  simp [pairOutputError]

def actualWeightedReleaseError (ω:RenewalSample) (i:ℤ) (r:ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioo (0:ℝ) 1,
    (pairLabelSteady ω false i h+pairLabelSteady ω true i h)*pairReleaseError h r

lemma actualWeightedReleaseError_measurable (i:ℤ) :
    Measurable (fun p:RenewalSample×ℝ=>actualWeightedReleaseError p.1 i p.2) := by
  let F (p:(RenewalSample×ℝ)×ℝ) := (p.1.1,p.2)
  let G (p:(RenewalSample×ℝ)×ℝ) := (p.2,p.1.2)
  have hF : Measurable F := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable G := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  unfold actualWeightedReleaseError
  exact ((((pairLabelSteady_measurable false i).add (pairLabelSteady_measurable true i)).comp hF).mul
    (pairReleaseError_measurable.comp hG)).lintegral_prod_right'

lemma actualWeightedReleaseError_shift (ω:RenewalSample) (j i:ℤ) (r:ℝ) :
    actualWeightedReleaseError (palmShift j ω) i r=actualWeightedReleaseError ω (i+j) r := by
  unfold actualWeightedReleaseError
  simp_rw [pairLabelSteady_shift]

/-- One actual source-window contribution to both label errors, with
arbitrary already accumulated true release density. The factor is
exactly the total release weight, since the two starting labels swap
stay and cross under physical reflection. -/
theorem actualOneReleaseError_bound (ω:RenewalSample) (i:ℤ) (r:ℝ) :
    pairOutputError (actualPairOneReleaseOutput ω i false r) (actualPairOneReleaseComparison ω i r)+
    pairOutputError (actualPairOneReleaseOutput ω i true r) (actualPairOneReleaseComparison ω i r)≤
      actualWeightedReleaseError ω i r := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  let A h := pairLabelSteady ω false i h
  let B h := pairLabelSteady ω true i h
  let H:ℝ→ℝ×ℝ:=fun h=>(h,r)
  have hH:Measurable H:=measurable_id.prodMk measurable_const
  let X:ℝ→ℝ≥0∞:=(fun p:ℝ×ℝ=>pairStay p.1 p.2)∘H
  let Y:ℝ→ℝ≥0∞:=(fun p:ℝ×ℝ=>pairCross p.1 p.2)∘H
  let Z:ℝ→ℝ≥0∞:=(fun p:ℝ×ℝ=>exteriorReleaseFlux p.1 p.2 0)∘H
  have hA:Measurable A := (pairLabelSteady_measurable false i).comp (measurable_const.prodMk measurable_id)
  have hB:Measurable B := (pairLabelSteady_measurable true i).comp (measurable_const.prodMk measurable_id)
  have hX:Measurable X := pairStay_measurable.comp hH
  have hY:Measurable Y := pairCross_measurable.comp hH
  have hZ:Measurable Z := exteriorReleaseFlux_joint_measurable.comp hH
  have hFin:∀ᵐh∂μ,A h≠⊤∧B h≠⊤ := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with h hh
    have hCap := (actual_pair_label_sum_cap ω i hh).2
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hCap),
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hCap)⟩
  have h := two_mixture_lintegral_error μ A B X Y Z hA hB hX hY hZ hFin
  simpa only [A,B,X,Y,Z,H,Function.comp_apply,μ,actualPairOneReleaseOutput,actualPairOneReleaseComparison,
    actualWeightedReleaseError,pairLabelAttempt,pairReleaseError,if_true,if_pos rfl,if_neg (by decide :false≠true),if_neg (by decide :true≠false)] using h

/-- Genuine per-source total error mass, before selecting any receiving
closed phase. This is exactly the source constant 2Ab/√π. -/
theorem actual_weighted_release_error_mass (ω:RenewalSample) (i:ℤ) :
    (∫⁻r,actualWeightedReleaseError ω i r)≤ENNReal.ofReal (2*pairCap*pairWidth/√π) := by
  let A h := pairLabelSteady ω false i h+pairLabelSteady ω true i h
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hA:Measurable A := ((pairLabelSteady_measurable false i).add
    (pairLabelSteady_measurable true i)).comp (measurable_const.prodMk measurable_id)
  let C (h:ℝ) := ENNReal.ofReal (pairWidth/(√π*√h))
  have hK:∀ᵐh∂μ,(∫⁻r,pairReleaseError h r)≤C h:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with h hh
    exact pairReleaseError_mass hh.1
  have hM := weighted_error_lintegral_le μ A pairReleaseError C hA pairReleaseError_measurable hK
  apply hM.trans
  have hC:=pairCap_ge_one actual_pairEta_cap_scalar.1
  have hB:0≤pairCap*pairWidth/√π := by unfold pairWidth;positivity
  let f (h:ℝ) := pairCap*pairWidth/√π*h^(-1/2:ℝ)
  calc
    _≤∫⁻h in Ioo (0:ℝ) 1,ENNReal.ofReal (f h) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro h hh
      have h1 := mul_le_mul_left (actual_pair_label_sum_cap ω i hh).2 (C h)
      unfold C at h1
      rw [←ENNReal.ofReal_mul (by linarith :0≤pairCap)] at h1
      apply h1.trans_eq
      congr 1
      unfold f
      rw [show (-1/2:ℝ)= -(1/2:ℝ) by ring,Real.rpow_neg hh.1.le,←sqrt_eq_rpow]
      ring
    _=ENNReal.ofReal (2*pairCap*pairWidth/√π) := by
      have hI:IntervalIntegrable f volume 0 1 := by
        unfold f
        exact (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by norm_num : (-1:ℝ)< -1/2)).const_mul _
      have hII : IntegrableOn f (Ioo 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hI
      rw [←ofReal_integral_eq_lintegral_ofReal hII (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
        exact mul_nonneg hB (Real.rpow_nonneg hh.1.le _)),setIntegral_congr_set (Ioo_ae_eq_Ioc : (Ioo (0:ℝ) 1:Set ℝ)=ᵐ[volume] Ioc 0 1),
        ←intervalIntegral.integral_of_le (by norm_num)]
      unfold f
      rw [intervalIntegral.integral_const_mul,integral_rpow (r:=-1/2) (Or.inl (by norm_num))]
      congr 1
      norm_num [Real.zero_rpow]
      ring

end Caloric.Actual
