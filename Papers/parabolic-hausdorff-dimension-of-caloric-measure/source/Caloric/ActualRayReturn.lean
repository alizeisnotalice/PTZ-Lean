import Caloric.ActualPointHitLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Draft recurrence of the true point hit, with probability one.
This is obtained from the actual CDF, not from an assumed recurrence
or an abstract geometric return kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory ProbabilityTheory intervalIntegral

theorem rayCDFAnalytic_scaled_argument {b x : ℝ} (hb : 0<b) (hx : 0<x) :
    rayCDFAnalytic b ((b/x)^2/2)=
      1-2*(∫ y in 0..x,gaussianPDFReal 0 1 y) := by
  have hbx : 0<b/x := div_pos hb hx
  have h : rayScale b ((b/x)^2/2)=x := by
    unfold rayScale
    rw [show 2*((b/x)^2/2)=(b/x)^2 by ring,Real.sqrt_sq hbx.le]
    field_simp [hb.ne',hx.ne']
  rw [rayCDFAnalytic,h]

theorem actual_ray_hit_mass_one {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (i : Fin n) {b : ℝ} (hb : 0<b) :
    rayHitTimeLaw P i b univ=1 := by
  letI := hP.probability
  let μ := rayHitTimeLaw P i b
  letI : IsFiniteMeasure μ := rayHitTimeLaw_finite i b
  have hLe : μ univ≤1 := by
    unfold μ rayHitTimeLaw
    have hm : Measurable (fun p : SpatialPath n=>(exitTime .forward (rayDomain i b) (rayPole n) p).toReal) :=
      ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) (rayDomain_open i b) (rayPole n))
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp only [preimage_univ,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hF : Continuous (fun x : ℝ=>1-2*(∫ y in 0..x,gaussianPDFReal 0 1 y)) := by
    apply continuous_const.sub
    exact continuous_const.mul (intervalIntegral.differentiable_integral_of_continuous
      gaussian_unit_pdf_continuous).continuous
  have hT : Tendsto (fun x : ℝ=>1-2*(∫ y in 0..x,gaussianPDFReal 0 1 y))
      (𝓝[>] 0) (𝓝 1) := by
    have h' : ContinuousWithinAt (fun x : ℝ=>1-2*(∫ y in 0..x,gaussianPDFReal 0 1 y)) (Ioi 0) 0 :=
      hF.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt] using h' 
  have hLower : 1≤(μ univ).toReal := by
    apply le_of_tendsto hT
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0<x at hx
    let t := (b/x)^2/2
    have ht : 0<t := by unfold t;positivity
    rw [←rayCDFAnalytic_scaled_argument hb hx]
    rw [←rayHitTimeLaw_Iio_real hP i hb ht]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
  apply le_antisymm hLe
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact (by norm_num : (1:ℝ≥0∞)=ENNReal.ofReal 1) ▸ ENNReal.ofReal_le_ofReal hLower

theorem actual_ray_hit_finite_ae {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (i : Fin n) {b : ℝ} (hb : 0<b) :
    ∀ᵐ p ∂P,exitTime .forward (rayDomain i b) (rayPole n) p≠⊤ := by
  letI := hP.probability
  have h := actual_ray_hit_mass_one hP i hb
  have hm : Measurable (fun p : SpatialPath n=>(exitTime .forward (rayDomain i b) (rayPole n) p).toReal) :=
    ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) (rayDomain_open i b) (rayPole n))
  rw [rayHitTimeLaw,Measure.map_apply hm MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ] at h
  have he : P (finiteExitSet .forward (rayDomain i b) (rayPole n))ᶜ=0 := by
    rw [measure_compl (finiteExitSet_measurable (c:=.forward) (rayDomain_open i b) (rayPole n))
      (measure_ne_top _ _),measure_univ,h,tsub_self]
  exact ae_iff.mpr he

end Caloric.Actual
