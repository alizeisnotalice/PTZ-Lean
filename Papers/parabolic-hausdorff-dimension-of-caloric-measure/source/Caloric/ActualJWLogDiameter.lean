import Caloric.ActualJWCapacityScaledContent
import Caloric.ActualJWFirstVariation
/-! A strict positive normalized Robin lower bound follows directly
from true logarithmic energy on a half-coordinate square. This
uses its Euclidean diameter √2/2<3/4, rather than an assumed sharp
capacity of the surrounding disk. It supplies a uniform γ₀>0 for
the local replacement ratios with the exact 2ℓ normalization.
Source-only. -/
noncomputable section
open scoped ENNReal Classical
namespace Caloric.Actual
open Set MeasureTheory Metric
open Caloric.JWFrostman

theorem jw_half_square_diameter_three_quarters {K:Set (PlaneParam 2)}
    (hK:∀x∈K,∀i,0≤x i∧x i≤1/2):
    ∀x∈K,∀y∈K,dist x y≤3/4:=by
  intro x hx y hy
  have hCoord(i:Fin 2):|x i-y i|≤1/2:=
    abs_le.mpr ⟨by linarith [(hK x hx i).1,(hK y hy i).2],
      by linarith [(hK x hx i).2,(hK y hy i).1]⟩
  have hSq(i:Fin 2):(x i-y i)^2≤(1/2:ℝ)^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCoord i) 2
  rw [dist_eq_norm]
  have hEq:‖x-y‖^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rfl
  nlinarith [hEq,hSq 0,hSq 1,norm_nonneg (x-y)]

theorem jwLogKernel_lower_of_dist_le
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {x y:X}{d:ℝ}(hd:0<d)(hd1:d≤1)(h:dist x y≤d):
    ENNReal.ofReal (-Real.log d)≤jwLogKernel x y:=by
  by_cases he:x=y
  · subst y
    rw [jwLogKernel_diag]
    exact le_top
  · rw [jwLogKernel_diameter_one he (h.trans hd1)]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log (dist_pos.mpr he) h))

theorem jwLogEnergy_lower_of_support_diameter
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (μ:Measure X)[IsProbabilityMeasure μ]{K:Set X}(hSupp:μ Kᶜ=0)
    {d:ℝ}(hd:0<d)(hd1:d≤1)
    (hDiam:∀x∈K,∀y∈K,dist x y≤d):
    ENNReal.ofReal (-Real.log d)≤jwLogEnergy μ:=by
  have hAE:∀ᵐ x∂μ,x∈K:=ae_iff.mpr hSupp
  have hPot:∀x∈K,ENNReal.ofReal (-Real.log d)≤jwLogPotential μ x:=by
    intro x hx
    unfold jwLogPotential
    calc
      _=∫⁻y,ENNReal.ofReal (-Real.log d)∂μ:=by simp
      _≤_:=lintegral_mono_ae (hAE.mono fun y hy=>jwLogKernel_lower_of_dist_le hd hd1
        (hDiam x hx y hy))
  unfold jwLogEnergy
  calc
    _=∫⁻x,ENNReal.ofReal (-Real.log d)∂μ:=by simp
    _≤_:=lintegral_mono_ae (hAE.mono hPot)

theorem jwLogCapacity_upper_of_diameter
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (K:Set X){d:ℝ}(hd:0<d)(hd1:d≤1)
    (hDiam:∀x∈K,∀y∈K,dist x y≤d):
    jwLogCapacity K≤d:=by
  have hMin:ENNReal.ofReal (-Real.log d)≤jwLogMinEnergy K:=by
    apply le_sInf
    rintro a ⟨μ,hProb,hSupp,rfl⟩
    letI:IsProbabilityMeasure μ:=hProb
    exact jwLogEnergy_lower_of_support_diameter μ hSupp hd hd1 hDiam
  unfold jwLogCapacity
  split_ifs with H
  · exact hd.le
  · rw [←Real.exp_log hd]
    apply Real.exp_le_exp.mpr
    have h:=ENNReal.toReal_mono H hMin
    rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hd.le hd1))] at h
    linarith

theorem jw_half_square_capacity_upper {K:Set (PlaneParam 2)}
    (hK:∀x∈K,∀i,0≤x i∧x i≤1/2):
    jwLogCapacity K≤3/4:=
  jwLogCapacity_upper_of_diameter K (by norm_num) (by norm_num)
    (jw_half_square_diameter_three_quarters hK)

theorem jw_half_square_uniform_robin {K:Set (PlaneParam 2)}
    (hK:∀x∈K,∀i,0≤x i∧x i≤1/2)(hCap:0<jwLogCapacity K):
    0< -Real.log (3/4:ℝ) ∧
      -Real.log (3/4:ℝ)≤-Real.log (jwLogCapacity K):=
  ⟨neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)),
    neg_le_neg (Real.log_le_log hCap (jw_half_square_capacity_upper hK))⟩

#print axioms jwLogEnergy_lower_of_support_diameter
#print axioms jwLogCapacity_upper_of_diameter
#print axioms jw_half_square_uniform_robin
end Caloric.Actual
