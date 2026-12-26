import R324.ActualHeatSquareSequenceLp
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {Y:Type*}[MeasurableSpace Y]
lemma lintegral_power_le_mass (ν:Measure Y)(f:Y→ℝ≥0∞)(hf:Measurable f){p:ℝ}(hp:1<p):
    (∫⁻y,f y ∂ν)^p≤(ν univ)^(p-1)*(∫⁻y,(f y)^p ∂ν):=by
  have hq:=Real.HolderConjugate.conjExponent hp
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν hq hf.aemeasurable (g:=fun _=>1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,one_mul] at hh
  have hR:=ENNReal.rpow_le_rpow hh (by linarith:0≤p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:p≠0),ENNReal.rpow_one,
    ←ENNReal.rpow_mul,Real.conjExponent,show 1/(p/(p-1))*p=p-1 by field_simp <;> ring,mul_comm] at hR
  exact hR
end
end R324
