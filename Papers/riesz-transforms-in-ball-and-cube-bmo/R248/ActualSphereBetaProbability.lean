import R248.ActualSphereBetaMoment
import R248.ActualSpherePotential
namespace R248.Actual
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

def sphereBetaProb (d:ℕ):Measure ℝ :=
  (ENNReal.ofReal (betaSphereMass d))⁻¹ •
    (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun v=>ENNReal.ofReal (betaSphereDensity d v))

lemma sphereBetaDensity_measurable (d:ℕ):Measurable (betaSphereDensity d):=by unfold betaSphereDensity;fun_prop
lemma sphereBetaProb_probability {d:ℕ} (hd:2≤d):IsProbabilityMeasure (sphereBetaProb d) := by
  refine ⟨?_⟩
  unfold sphereBetaProb
  rw [Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hnon:0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] betaSphereDensity d:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hw=>(betaSphereDensity_pos hw).le)
  rw [←ofReal_integral_eq_lintegral_ofReal (betaSphereDensity_integrable hd) hnon]
  change (ENNReal.ofReal (betaSphereMass d))⁻¹ * ENNReal.ofReal (betaSphereMass d)=1
  exact ENNReal.inv_mul_cancel (by exact (ENNReal.ofReal_pos.mpr (betaSphereMass_pos hd)).ne') ENNReal.ofReal_ne_top
lemma sphereBetaProb_ae_mem (d:ℕ):∀ᵐ v ∂sphereBetaProb d,v∈Ioo (0:ℝ) 1 := by
  have h:=ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo
  unfold sphereBetaProb
  exact h.filter_mono ((Measure.smul_absolutelyContinuous).trans
    (withDensity_absolutelyContinuous _ _)).ae_le

lemma sphereBetaProb_integral {d:ℕ} (hd:2≤d) (f:ℝ→ℝ):
    (∫ v,f v ∂sphereBetaProb d)=
      (∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*f v)/betaSphereMass d := by
  unfold sphereBetaProb
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (betaSphereMass_pos hd).le,
    integral_withDensity_eq_integral_toReal_smul ((sphereBetaDensity_measurable d).ennreal_ofReal)
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  have he : (fun v:ℝ=>(ENNReal.ofReal (betaSphereDensity d v)).toReal • f v) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun v=>betaSphereDensity d v*f v):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [ENNReal.toReal_ofReal (betaSphereDensity_pos hv).le,smul_eq_mul]
  rw [integral_congr_ae he,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma sphereBetaProb_first_moment {d:ℕ} (hd:2≤d):
    (∫ v,v ∂sphereBetaProb d)=1-1/(d:ℝ) := by
  rw [sphereBetaProb_integral hd]
  simp_rw [mul_comm (betaSphereDensity d _)]
  exact betaSphere_first_moment hd

lemma sphereBetaProb_integrable_contOn {d:ℕ} (hd:2≤d) {f:ℝ→ℝ}
    (hf:ContinuousOn f (Icc 0 1)) (hm:Measurable f):
    Integrable f (sphereBetaProb d) := by
  letI:=sphereBetaProb_probability hd
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hf
  exact (integrable_const M).mono' hm.aestronglyMeasurable
    ((sphereBetaProb_ae_mem d).mono (fun v hv=>hM v ⟨hv.1.le,hv.2.le⟩))

lemma sphereTau_beta_prob {d:ℕ} (hd:2≤d) (l:ℕ) (ρ:ℝ):
    sphereTau d l ρ=∫ v,sphereBetaWeight ρ v*(ρ*v)^l ∂sphereBetaProb d := by
  rw [sphereBetaProb_integral hd]
  unfold sphereTau
  simp_rw [mul_assoc]

#print axioms sphereBetaProb_probability
#print axioms sphereTau_beta_prob
end
end R248.Actual
