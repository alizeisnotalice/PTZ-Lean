import Caloric.ActualContactLemma
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Uniform actual translated heat-kernel mass on bounded physical
time windows. These estimates support the distributional source and
smoothing proof, including a finite measure over all emission times.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace Caloric.Actual
open Set Metric Real Filter MeasureTheory

def shiftedPhysicalHeat {n : ℕ} (y z : Spatial n×ℝ) :=
  heatKernel (z.1-y.1) (z.2-y.2)

theorem shiftedPhysicalHeat_nonneg {n : ℕ} (y z : Spatial n×ℝ) :
    0≤shiftedPhysicalHeat y z := heatKernel_nonneg _ _

theorem shiftedPhysicalHeat_joint_measurable {n : ℕ} :
    Measurable (fun p : (Spatial n×ℝ)×(Spatial n×ℝ)=>shiftedPhysicalHeat p.1 p.2) := by
  exact heatKernel_measurable.comp ((measurable_snd.fst.sub measurable_fst.fst).prodMk
    (measurable_snd.snd.sub measurable_fst.snd))

theorem shiftedPhysicalHeat_measurable {n : ℕ} (y : Spatial n×ℝ) :
    Measurable (shiftedPhysicalHeat y) :=
  shiftedPhysicalHeat_joint_measurable.comp (measurable_const.prodMk measurable_id)

theorem physical_heat_mass_time_le_one {n : ℕ} (y : Spatial n×ℝ) (t : ℝ) :
    (∫⁻ x : Spatial n,ENNReal.ofReal (shiftedPhysicalHeat y (x,t)))≤1 := by
  by_cases ht:0<t-y.2
  · let T : ℝ≥0 := ⟨t-y.2,ht.le⟩
    have hT : 0<T := ht
    exact (heatKernel_translate_lintegral_one y.1 hT).le
  · simp [shiftedPhysicalHeat,heatKernel,ht]

theorem physical_heat_window_bound {n : ℕ} (y : Spatial n×ℝ) {a b M : ℝ}
    (hM : 0≤M) (q : Spatial n×ℝ→ℝ)
    (hq : Measurable q) (hBound : ∀ z,‖q z‖≤M)
    (hSupp : ∀ z,z.2∉Icc a b → q z=0) :
    (∫⁻ z,ENNReal.ofReal ‖shiftedPhysicalHeat y z*q z‖)≤
      ENNReal.ofReal M*volume (Icc a b) := by
  let F (z : Spatial n×ℝ) := ENNReal.ofReal ‖shiftedPhysicalHeat y z*q z‖
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((shiftedPhysicalHeat_measurable y).mul hq).norm
  change (∫⁻ z,F z ∂(volume : Measure (Spatial n)).prod (volume : Measure ℝ))≤_
  rw [lintegral_prod_symm _ hF.aemeasurable]
  have hpoint (t : ℝ) : (∫⁻ x : Spatial n,F (x,t))≤
      (Icc a b).indicator (fun _=>ENNReal.ofReal M) t := by
    by_cases ht:t∈Icc a b
    · rw [indicator_of_mem ht]
      calc
        _≤∫⁻ x : Spatial n,ENNReal.ofReal M*ENNReal.ofReal (shiftedPhysicalHeat y (x,t)) := by
          apply lintegral_mono
          intro x
          change ENNReal.ofReal ‖shiftedPhysicalHeat y (x,t)*q (x,t)‖≤ENNReal.ofReal M*ENNReal.ofReal (shiftedPhysicalHeat y (x,t))
          rw [←ENNReal.ofReal_mul hM,norm_mul,Real.norm_of_nonneg (shiftedPhysicalHeat_nonneg _ _)]
          exact ENNReal.ofReal_le_ofReal (by rw [mul_comm M];exact mul_le_mul_of_nonneg_left (hBound _) (shiftedPhysicalHeat_nonneg _ _))
        _=ENNReal.ofReal M*(∫⁻ x : Spatial n,ENNReal.ofReal (shiftedPhysicalHeat y (x,t))) := by
          have hm : Measurable (fun x : Spatial n=>ENNReal.ofReal (shiftedPhysicalHeat y (x,t))) :=
            ENNReal.measurable_ofReal.comp ((shiftedPhysicalHeat_measurable y).comp (measurable_id.prodMk measurable_const))
          exact lintegral_const_mul _ hm
        _≤_ := by simpa using mul_le_mul_right (physical_heat_mass_time_le_one y t) (ENNReal.ofReal M)
    · rw [indicator_of_notMem ht]
      have he : (fun x : Spatial n=>F (x,t))=(fun _=>0) := by
        funext x
        simp [F,hSupp (x,t) ht]
      simp [he]
  exact (lintegral_mono hpoint).trans_eq (by rw [lintegral_indicator measurableSet_Icc];simp)

theorem physical_heat_window_integrable {n : ℕ} (y : Spatial n×ℝ) {a b M : ℝ}
    (hM : 0≤M) (q : Spatial n×ℝ→ℝ) (hq : Measurable q)
    (hBound : ∀ z,‖q z‖≤M) (hSupp : ∀ z,z.2∉Icc a b → q z=0) :
    Integrable (fun z=>shiftedPhysicalHeat y z*q z) ∧
      (∫ z,‖shiftedPhysicalHeat y z*q z‖)≤
        (ENNReal.ofReal M*volume (Icc a b)).toReal := by
  have hfinite : ENNReal.ofReal M*volume (Icc a b)≠∞ := by
    rw [Real.volume_Icc];finiteness
  exact actual_bochner_of_norm_bound volume _ ((shiftedPhysicalHeat_measurable y).mul hq).aestronglyMeasurable
    hfinite (physical_heat_window_bound y hM q hq hBound hSupp)

theorem physical_heat_test_window {n : ℕ} {q : Spatial n×ℝ→ℝ}
    (hq : Continuous q) (hqc : HasCompactSupport q) :
    ∃ a b M : ℝ, 0≤M ∧ (∀ z,‖q z‖≤M) ∧
      ∀ z,z.2∉Icc a b → q z=0 := by
  obtain ⟨M,hM⟩ := hqc.exists_bound_of_continuous hq
  have hcompact := hqc.isCompact.image continuous_snd
  obtain ⟨a,ha⟩ := hcompact.bddBelow
  obtain ⟨b,hb⟩ := hcompact.bddAbove
  refine ⟨a,b,max M 0,le_max_right _ _,fun z=>(hM z).trans (le_max_left _ _),?_⟩
  intro z hz
  by_contra hqz
  have hh : z.2∈Prod.snd '' tsupport q := ⟨z,subset_tsupport _ hqz,rfl⟩
  exact hz ⟨ha hh,hb hh⟩

theorem physical_heat_compact_integrable {n : ℕ} (y : Spatial n×ℝ)
    {q : Spatial n×ℝ→ℝ} (hq : Continuous q) (hqc : HasCompactSupport q) :
    Integrable (fun z=>shiftedPhysicalHeat y z*q z) := by
  obtain ⟨a,b,M,hM,hBound,hSupp⟩ := physical_heat_test_window hq hqc
  exact (physical_heat_window_integrable y hM q hq.measurable hBound hSupp).1

/-- Joint integral is absolutely integrable with a uniform heat mass
bound, for every finite collection or actual finite measure of
source points. -/
theorem physical_heat_joint_integrable {n : ℕ} (μ : Measure (Spatial n×ℝ)) [IsFiniteMeasure μ]
    {q : Spatial n×ℝ→ℝ} (hq : Continuous q) (hqc : HasCompactSupport q) :
    Integrable (fun p : (Spatial n×ℝ)×(Spatial n×ℝ)=>shiftedPhysicalHeat p.1 p.2*q p.2)
      (μ.prod volume) := by
  obtain ⟨a,b,M,hM,hBound,hSupp⟩ := physical_heat_test_window hq hqc
  let F (p : (Spatial n×ℝ)×(Spatial n×ℝ)) := shiftedPhysicalHeat p.1 p.2*q p.2
  have hF : Measurable F := shiftedPhysicalHeat_joint_measurable.mul (hq.measurable.comp measurable_snd)
  have hB : ENNReal.ofReal M*volume (Icc a b)≠∞ := by rw [Real.volume_Icc];finiteness
  refine ⟨hF.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hm : Measurable (fun p=>ENNReal.ofReal ‖F p‖) := ENNReal.measurable_ofReal.comp hF.norm
  change (∫⁻ p,ENNReal.ofReal ‖F p‖ ∂μ.prod volume)<∞
  rw [lintegral_prod _ hm.aemeasurable]
  have hbound : (∫⁻ y,∫⁻ z,ENNReal.ofReal ‖F (y,z)‖ ∂volume ∂μ)≤
      (ENNReal.ofReal M*volume (Icc a b))*μ univ := by
    calc
      _≤∫⁻ _ : Spatial n×ℝ,ENNReal.ofReal M*volume (Icc a b) ∂μ :=
        lintegral_mono (fun y=>physical_heat_window_bound y hM q hq.measurable hBound hSupp)
      _=_ := by simp
  exact hbound.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hB (measure_ne_top _ _)))

end Caloric.Actual
