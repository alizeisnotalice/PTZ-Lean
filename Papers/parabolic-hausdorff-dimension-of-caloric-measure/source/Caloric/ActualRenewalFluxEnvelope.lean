import Caloric.ActualReleaseFlux
import Caloric.ActualIntegralTailBound
import Caloric.ActualPositiveRenewalSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform true release-flux majorant and infinite older-window
integral bound. At closure separation kP−1, the actual sum of the
two endpoint densities is bounded by the ray/pocket envelope. The
full steady flux is a separate positive-series construction. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory intervalIntegral

def realRenewalFluxEnvelope (w r h:ℝ) : ℝ :=
  √h/(π*r^(3/2:ℝ))+16*w^2/(π^3*r^2)

lemma realRenewalFluxEnvelope_nonneg {w r h:ℝ} (hr:0<r) (hh:0≤h) :
    0≤realRenewalFluxEnvelope w r h := by
  unfold realRenewalFluxEnvelope;positivity

lemma realRenewalFluxEnvelope_antitone {w r R h:ℝ} (hr:0<r) (hR:r≤R) (hh:0≤h) :
    realRenewalFluxEnvelope w R h≤realRenewalFluxEnvelope w r h := by
  have hR0 := hr.trans_le hR
  unfold realRenewalFluxEnvelope
  apply add_le_add
  · apply div_le_div_of_nonneg_left (sqrt_nonneg h) (by positivity)
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hr.le hR (by norm_num)) pi_pos.le
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR _) (by positivity)

theorem actual_release_envelope {a b x:ℝ} (hab:a<b) (hx:x∈Icc a b)
    {h:ℝ≥0} (hh:0<h) {r:ℝ} (hr:0<r) :
    releaseLeftDensityLeb a b x h r+releaseRightDensityLeb a b x h r≤
      ENNReal.ofReal (realRenewalFluxEnvelope (b-a) r (h:ℝ)) := by
  apply (actual_release_total_density_bound hab hx hh hr).trans
  unfold pocketDensityEnvelope
  rw [if_pos hr]
  have hb0 : 0≤exteriorB (h:ℝ) r := by unfold exteriorB;positivity
  have hp0 : 0≤8*(b-a)^2/(π^3*r^2) := by positivity
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hExt := exteriorB_upper h.coe_nonneg hr
  unfold realRenewalFluxEnvelope
  have he : 2*(√(h:ℝ)/(2*π*r^(3/2:ℝ)))=√(h:ℝ)/(π*r^(3/2:ℝ)) := by
    field_simp [pi_pos.ne',ne_of_gt (rpow_pos_of_pos hr (3/2))] <;> ring
  calc
    _≤2*(√(h:ℝ)/(2*π*r^(3/2:ℝ)))+2*(8*(b-a)^2/(π^3*r^2)) := by gcongr
    _=_ := by rw [he]; ring

theorem realRenewalFluxEnvelope_integral {w r:ℝ} (hr:0<r) :
    (∫ h in Ioo (0:ℝ) 1,realRenewalFluxEnvelope w r h)=
      2/(3*π*r^(3/2:ℝ))+16*w^2/(π^3*r^2) := by
  let A := 1/(π*r^(3/2:ℝ))
  let B := 16*w^2/(π^3*r^2)
  have he (h:ℝ) : realRenewalFluxEnvelope w r h=A*√h+B := by
    unfold A B realRenewalFluxEnvelope
    ring
  simp_rw [he]
  rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_add (continuous_sqrt.intervalIntegrable _ _ |>.const_mul A) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,one_mul,Real.sqrt_eq_rpow]
  rw [integral_rpow (r:=1/2) (Or.inl (by norm_num))]
  unfold A B
  norm_num [Real.zero_rpow] <;> field_simp [pi_pos.ne',ne_of_gt (rpow_pos_of_pos hr (3/2))] <;> ring

lemma realRenewalFluxEnvelope_integrable {w r:ℝ} (hr:0<r) :
    IntegrableOn (realRenewalFluxEnvelope w r) (Ioo 0 1) := by
  have hc : Continuous (realRenewalFluxEnvelope w r) := by
    unfold realRenewalFluxEnvelope
    exact (continuous_sqrt.div_const _).add continuous_const
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem actual_earlier_window_integral_bound {a b x:ℝ} (hab:a<b) (hx:x∈Icc a b)
    {k:ℕ} (hk:0<k) {r:ℝ} (hr:((k:ℝ)*pairSpacing-1)≤r) :
    (∫⁻ h in Ioo (0:ℝ) 1,
      releaseLeftDensityLeb a b x h.toNNReal r+releaseRightDensityLeb a b x h.toNNReal r)≤
      ENNReal.ofReal (2/(3*π*((k:ℝ)*pairSpacing-1)^(3/2:ℝ))+
        16*(b-a)^2/(π^3*((k:ℝ)*pairSpacing-1)^2)) := by
  let R := (k:ℝ)*pairSpacing-1
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hR : 0<R := by unfold R pairSpacing;linarith
  have hr0 : 0<r := hR.trans_le hr
  have hM : ∀ h∈Ioo (0:ℝ) 1,
      releaseLeftDensityLeb a b x h.toNNReal r+releaseRightDensityLeb a b x h.toNNReal r≤
        ENNReal.ofReal (realRenewalFluxEnvelope (b-a) R h) := by
    intro h hh
    have h0 := Real.toNNReal_pos.2 hh.1
    have h := actual_release_envelope hab hx (h:=h.toNNReal) h0 hr0
    rw [Real.coe_toNNReal _ hh.1.le] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (realRenewalFluxEnvelope_antitone hR hr hh.1.le))
  refine (setLIntegral_mono' measurableSet_Ioo hM).trans ?_
  have hNonneg : 0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] realRenewalFluxEnvelope (b-a) R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    exact realRenewalFluxEnvelope_nonneg hR hh.1.le
  rw [←ofReal_integral_eq_lintegral_ofReal (realRenewalFluxEnvelope_integrable hR) hNonneg,
    realRenewalFluxEnvelope_integral hR]

end Caloric.Actual
