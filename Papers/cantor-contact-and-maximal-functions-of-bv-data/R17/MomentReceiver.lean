import R17.PotentialModulus
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace R17
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Holder with the constant function gives an exact weighted p-moment
bound for any finite measure. No normalization (including zero mass)
is assumed. -/
theorem finite_measure_moment_holder (ν:Measure Y) {f:Y→ℝ≥0∞}
    (hf:AEMeasurable f ν) {p:ℝ} (hp:1<p) :
    (∫⁻ y,f y ∂ν)^p≤ν univ^(p-1)*(∫⁻y,(f y)^p ∂ν) := by
  have hp0:0<p:=(by norm_num:(0:ℝ)<1).trans hp
  have hq:0≤1-1/p :=sub_nonneg.mpr ((div_le_one hp0).2 hp.le)
  have H:=ENNReal.lintegral_mul_norm_pow_le (μ:=ν)
    (hf.pow_const p) (show AEMeasurable (fun _ : Y=>(1:ℝ≥0∞)) ν from aemeasurable_const)
    (p:=1/p) (q:=1-1/p) (by positivity) hq (by ring)
  simp only [ENNReal.one_rpow, mul_one,lintegral_const,one_mul] at H
  simp_rw [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  have H' := ENNReal.rpow_le_rpow H hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show (1/p)*p=1 by field_simp,show (1-1/p)*p=p-1 by field_simp <;> ring,ENNReal.rpow_one,mul_comm] at H'
  exact H'

/-- Mixed kernel estimate by actual Holder and Tonelli. The bound
depends on the true total measure to power p, uniformly for every
measurable kernel with controlled sourcewise p moments. -/
theorem kernel_moment_receiver (μ:Measure Z) [SFinite μ] (ν:Measure Y) [IsFiniteMeasure ν]
    {F:Z×Y→ℝ≥0∞} (hF:Measurable F) {p:ℝ} (hp:1<p)
    (C:ℝ≥0∞) (hC:∀ᵐ y∂ν,(∫⁻ z,(F (z,y))^p ∂μ)≤C) :
    (∫⁻ z,(∫⁻ y,F (z,y) ∂ν)^p ∂μ)≤C*(ν univ)^p := by
  have H:∀z,(∫⁻ y,F (z,y) ∂ν)^p≤ν univ^(p-1)*(∫⁻ y,(F (z,y))^p ∂ν) :=
    fun z=>finite_measure_moment_holder ν (hF.comp (measurable_const.prod_mk measurable_id)).aemeasurable hp
  have hM:Measurable (fun z=>∫⁻ y,(F (z,y))^p ∂ν):=
    (hF.pow_const _).lintegral_prod_right'
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const_mul _ hM,lintegral_lintegral_swap ((hF.pow_const p).aemeasurable)]
  have hbound := (lintegral_mono_ae hC).trans_eq (lintegral_const C)
  refine (mul_le_mul_left' hbound _).trans_eq ?_
  have hMass : ν univ^(p-1)*ν univ=ν univ^p := by
    calc
      _ = ν univ^(p-1)*ν univ^(1:ℝ) := by rw [ENNReal.rpow_one]
      _ = ν univ^((p-1)+1) := (ENNReal.rpow_add_of_nonneg (p-1) 1 (by linarith) (by norm_num)).symm
      _ = _ := by rw [sub_add_cancel]
  calc
    _ = C*(ν univ^(p-1)*ν univ):=by ac_rfl
    _ = _ := by rw [hMass]

end
end R17
