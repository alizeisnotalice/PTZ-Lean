import Caloric.ActualJWLogClip
import Caloric.ActualJWFirstVariation
import Caloric.ActualJWHarmonicKernel
import Mathlib.MeasureTheory.Measure.Regular
/-! True finite-pole Brownian exit is null on normalized capacity-zero
compact sets. A positive restriction of the actual exit law would,
by the genuine clipped logarithmic comparison, give a probability
supported on that compact set with finite actual logarithmic energy.
The same restriction principle applies to any finite-energy measure
and extends to Borel capacity-null subsets by inner regularity.
Source-only. -/
noncomputable section
open scoped ENNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Metric MeasureTheory

theorem jwLogCapacity_pos_of_finite_energy
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {K:Set X}(ν:Measure X)[IsProbabilityMeasure ν]
    (hS:ν Kᶜ=0)(hE:jwLogEnergy ν≠∞):
    0<jwLogCapacity K:=by
  have hLe:jwLogMinEnergy K≤jwLogEnergy ν:=sInf_le ⟨ν,inferInstance,hS,rfl⟩
  have hFin:jwLogMinEnergy K≠∞:=ne_top_of_le_ne_top hE hLe
  simp [jwLogCapacity,hFin,Real.exp_pos]

/-- Positive restriction of a finite measure, normalized to a true
probability on the original Borel subset. -/
def jwNormalizeRestriction {X:Type*}[MeasurableSpace X]
    (μ:Measure X)(K:Set X):Measure X:=(μ K)⁻¹ • μ.restrict K

theorem jwNormalizeRestriction_probability {X:Type*}[MeasurableSpace X]
    (μ:Measure X)[IsFiniteMeasure μ]{K:Set X}(h:μ K≠0):
    IsProbabilityMeasure (jwNormalizeRestriction μ K):=by
  constructor
  rw [jwNormalizeRestriction,Measure.smul_apply,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h (measure_ne_top μ _)

theorem jwNormalizeRestriction_supported {X:Type*}[MeasurableSpace X]
    (μ:Measure X){K:Set X}(hK:MeasurableSet K):
    jwNormalizeRestriction μ K Kᶜ=0:=by
  rw [jwNormalizeRestriction,Measure.smul_apply,Measure.restrict_apply hK.compl,
    compl_inter_self,measure_empty]
  simp

theorem jwNormalizeRestriction_energy_finite
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    [SecondCountableTopology X]
    (μ:Measure X)[IsFiniteMeasure μ]{K:Set X}
    (hK:MeasurableSet K)(hPos:μ K≠0)(hE:jwLogEnergy μ≠∞):
    jwLogEnergy (jwNormalizeRestriction μ K)≠∞:=by
  let c:ℝ≥0∞:=(μ K)⁻¹
  let ν:=jwNormalizeRestriction μ K
  have hc:c≠∞:=ENNReal.inv_ne_top.mpr hPos
  have hR:μ.restrict K≤μ:=Measure.restrict_le_self
  have hPot (x:X):jwLogPotential ν x≤c*jwLogPotential μ x:=by
    unfold jwLogPotential ν jwNormalizeRestriction
    rw [lintegral_smul_measure]
    change c*(∫⁻y,jwLogKernel x y∂μ.restrict K)≤c*(∫⁻y,jwLogKernel x y∂μ)
    exact mul_le_mul_right (lintegral_mono' hR le_rfl) c
  have hPM:Measurable (jwLogPotential μ):=jwLogPotential_measurable μ
  have hEbound:jwLogEnergy ν≤(c*c)*jwLogEnergy μ:=by
    unfold jwLogEnergy
    calc
      _≤∫⁻x,c*jwLogPotential μ x∂ν:=lintegral_mono hPot
      _=c*(∫⁻x,c*jwLogPotential μ x∂μ.restrict K):=by
        unfold ν jwNormalizeRestriction
        rw [lintegral_smul_measure]
        rfl
      _≤c*(∫⁻x,c*jwLogPotential μ x∂μ):=mul_le_mul_right (lintegral_mono' hR le_rfl) c
      _=_:=by rw [lintegral_const_mul _ hPM,mul_assoc]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc) hE) hEbound

/-- Any genuine finite-energy measure cannot charge Borel sets of
zero normalized capacity, independent of its mode of construction. -/
theorem jw_finite_energy_capacity_null
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    [SecondCountableTopology X]
    (μ:Measure X)[IsFiniteMeasure μ](hE:jwLogEnergy μ≠∞)
    {K:Set X}(hK:MeasurableSet K)(hCap:jwLogCapacity K=0):
    μ K=0:=by
  by_contra H
  let ν:=jwNormalizeRestriction μ K
  letI:IsProbabilityMeasure ν:=jwNormalizeRestriction_probability μ H
  have h:=jwLogCapacity_pos_of_finite_energy ν
    (jwNormalizeRestriction_supported μ hK)
    (jwNormalizeRestriction_energy_finite μ hK H hE)
  exact (ne_of_gt h) hCap

/-- Actual finite-pole harmonic exit has finite energy after
normalization on any positively charged compact exterior set.
The potential is bounded uniformly there by its separation
from the pole and boundedness of the entire local domain. -/
theorem jw_actual_positive_exit_restriction_finite_energy
    {D K:Set (Spatial 2)}(hD:IsOpen D)(hDb:Bornology.IsBounded D)
    (hK:IsCompact K)(hKD:K⊆Dᶜ)
    {x:Spatial 2}(hx:x∈D)(hPos:harmonicMeasure D x K≠0):
    jwLogEnergy (jwNormalizeRestriction (harmonicMeasure D x) K)≠∞:=by
  let μ:=harmonicMeasure D x
  letI:IsFiniteMeasure μ:=harmonicMeasure_finite hD x
  obtain ⟨L,hL⟩:=(Metric.isBounded_iff_subset_ball (0:Spatial 2)).mp (hDb.union hK.isBounded)
  let R:=max 1 (2*max L 0)
  have hR:1≤R:=le_max_left _ _
  have hL0:0≤max L 0:=le_max_right _ _
  have hDB:D⊆closedBall (0:Spatial 2) (max L 0):=by
    intro z hz
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hL (Or.inl hz))).le.trans
      (le_max_left _ _))
  have hKB:K⊆closedBall (0:Spatial 2) (max L 0):=by
    intro z hz
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hL (Or.inr hz))).le.trans
      (le_max_left _ _))
  obtain ⟨δ,hδ,hδD⟩:=Metric.isOpen_iff.mp hD x hx
  have hDist(y:Spatial 2)(hy:y∈K):∀z∈D,dist z y≤R:=by
    intro z hz
    have h1:=Metric.mem_closedBall.mp (hDB hz)
    have h2:=Metric.mem_closedBall.mp (hKB hy)
    have h3:=dist_triangle z (0:Spatial 2) y
    rw [dist_comm (0:Spatial 2) y] at h3
    exact (h3.trans (add_le_add h1 h2)).trans (by
      unfold R
      calc
        max L 0+max L 0=2*max L 0:=by ring
        _≤max 1 (2*max L 0):=le_max_right _ _)
  have hSep(y:Spatial 2)(hy:y∈K):δ≤dist x y:=by
    by_contra H
    have hb:y∈ball x δ:=Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_not_ge H)
    exact hKD hy (hδD hb)
  let c:ℝ≥0∞:=(μ K)⁻¹
  let C:ℝ≥0∞:=ENNReal.ofReal (Real.log R-Real.log δ)
  let ν:=jwNormalizeRestriction μ K
  letI:IsProbabilityMeasure ν:=jwNormalizeRestriction_probability μ hPos
  have hνSupp:ν Kᶜ=0:=jwNormalizeRestriction_supported μ hK.measurableSet
  have hc:c≠∞:=ENNReal.inv_ne_top.mpr hPos
  have hUp(y:Spatial 2)(hy:y∈K):jwLogPotential μ y≤C:=by
    have h:=jw_actual_exit_log_potential hD hL0 hDB hR (hKD hy) (hDist y hy) hx
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    have hLog:=Real.log_le_log hδ (hSep y hy)
    linarith
  have hPot(y:Spatial 2)(hy:y∈K):jwLogPotential ν y≤c*C:=by
    unfold jwLogPotential ν jwNormalizeRestriction
    rw [lintegral_smul_measure]
    change c*(∫⁻z,jwLogKernel y z∂μ.restrict K)≤c*C
    gcongr
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hUp y hy)
  have hAE:∀ᵐ y∂ν,jwLogPotential ν y≤c*C:=by
    filter_upwards [show ∀ᵐ y∂ν,y∈K from ae_iff.mpr hνSupp] with y hy
    exact hPot y hy
  have hEnergy:jwLogEnergy ν≤c*C:=by
    unfold jwLogEnergy
    calc
      _≤∫⁻_,c*C∂ν:=lintegral_mono_ae hAE
      _=_:=by rw [lintegral_const,measure_univ,mul_one]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) hEnergy

theorem jw_actual_harmonic_compact_capacity_null
    {D K:Set (Spatial 2)}(hD:IsOpen D)(hDb:Bornology.IsBounded D)
    (hK:IsCompact K)(hKD:K⊆Dᶜ)(hCap:jwLogCapacity K=0)
    {x:Spatial 2}(hx:x∈D):
    harmonicMeasure D x K=0:=by
  by_contra H
  let μ:=harmonicMeasure D x
  letI:IsFiniteMeasure μ:=harmonicMeasure_finite hD x
  let ν:=jwNormalizeRestriction μ K
  letI:IsProbabilityMeasure ν:=jwNormalizeRestriction_probability μ H
  have hFin:=jw_actual_positive_exit_restriction_finite_energy hD hDb hK hKD hx H
  have h:=jwLogCapacity_pos_of_finite_energy ν
    (jwNormalizeRestriction_supported μ hK.measurableSet) hFin
  exact (ne_of_gt h) hCap

/-- Borel exceptional sets whose every compact subset has zero
normalized logarithmic capacity have actual harmonic exit mass
zero; compact inner approximation is used, not a claimed Kellogg
regularity theorem. -/
theorem jw_actual_harmonic_Borel_capacity_null
    {D E:Set (Spatial 2)}(hD:IsOpen D)(hDb:Bornology.IsBounded D)
    (hE:MeasurableSet E)(hED:E⊆Dᶜ)
    (hCap:∀K⊆E,IsCompact K→jwLogCapacity K=0)
    {x:Spatial 2}(hx:x∈D):
    harmonicMeasure D x E=0:=by
  let μ:=harmonicMeasure D x
  letI:IsFiniteMeasure μ:=harmonicMeasure_finite hD x
  by_contra H
  have hPos:0<μ E:=bot_lt_iff_ne_bot.mpr H
  obtain ⟨K,hKE,hK,hPosK⟩:=MeasurableSet.exists_lt_isCompact (μ:=μ) hE hPos
  exact (ne_of_gt hPosK)
    (jw_actual_harmonic_compact_capacity_null hD hDb hK (hKE.trans hED)
      (hCap K hKE hK) hx)

#print axioms jwLogCapacity_pos_of_finite_energy
#print axioms jwNormalizeRestriction_energy_finite
#print axioms jw_finite_energy_capacity_null
#print axioms jw_actual_positive_exit_restriction_finite_energy
#print axioms jw_actual_harmonic_compact_capacity_null
#print axioms jw_actual_harmonic_Borel_capacity_null
end Caloric.Actual
