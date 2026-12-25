import R407.ActualSchattenReceiver
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
namespace R407
open Filter Set Matrix MeasureTheory UniformSpace
open scoped ENNReal Topology
noncomputable section
open Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {Γ:Type*} [Group Γ]
variable (m:Γ→ℂ)(p:ℝ)[Fact (1≤p)]
variable {X:Type*} [MeasurableSpace X](μ:Measure X)
variable {E:Set X}(hE:MeasurableSet E)(hE0:μ E≠0)(hEf:μ E≠∞)

lemma fieldSchur_indicator {C:ℝ}(h:finiteLabelSchurBound m p C)
    (a:ActualSchattenCompletion Γ p) :
    actualFieldSchur m p μ h (indicatorConstLp (schattenLpExponent p) hE hEf a)=
      indicatorConstLp (schattenLpExponent p) hE hEf (completedSchur m p h a) := by
  apply Lp.ext
  filter_upwards [actualFieldSchur_ae m p μ h (indicatorConstLp (schattenLpExponent p) hE hEf a),
    indicatorConstLp_coeFn (p:=schattenLpExponent p) (c:=a) (hs:=hE) (hμs:=hEf),
    indicatorConstLp_coeFn (p:=schattenLpExponent p) (c:=completedSchur m p h a) (hs:=hE) (hμs:=hEf)] with x h1 h2 h3
  rw [h1,h2,h3]
  by_cases hx:x∈E <;> simp [hx]

include hE hE0 hEf in
/-- Exact Bochner operator norm, not merely an upper bound: any genuine
positive finite measure cell tests the complete Schatten norm. -/
theorem actualFieldSchur_norm_eq {C:ℝ}(h:finiteLabelSchurBound m p C):
    ‖actualFieldSchur m p μ h‖=‖completedSchur m p h‖ := by
  apply le_antisymm (ContinuousLinearMap.norm_compLpL_le _)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  let r:=schattenLpExponent p
  have hr0:r≠0:=ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))
  have hrTop:r≠∞:=ENNReal.ofReal_ne_top
  have hv:0<(μ E).toReal^(1/r.toReal):=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hE0 hEf) _
  have hb:‖actualFieldSchur m p μ h (indicatorConstLp r hE hEf a)‖≤
      ‖actualFieldSchur m p μ h‖*‖indicatorConstLp r hE hEf a‖ :=
    (actualFieldSchur m p μ h).le_opNorm _
  rw [fieldSchur_indicator m p μ hE hEf h a,norm_indicatorConstLp hr0 hrTop,
    norm_indicatorConstLp hr0 hrTop] at hb
  apply le_of_mul_le_mul_right _ hv
  change _* (μ E).toReal^(1/r.toReal) ≤ _
  simpa only [Measure.real,mul_assoc,actualFieldSchur] using hb
end
end R407
