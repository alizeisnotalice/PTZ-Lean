import R407.GPPWKestenMoments
import R407.GPPWSpectralMoments
import Mathlib.MeasureTheory.Measure.WithDensity
namespace R407
open MeasureTheory Filter Topology Polynomial
open scoped ENNReal
noncomputable section

def gppwAngle (θ:ℝ) : gppwSpectrumInterval :=
  ⟨2*gppwSqrt*Real.cos θ,by
    change -4≤2*gppwSqrt*Real.cos θ ∧ 2*gppwSqrt*Real.cos θ≤4
    constructor
    · have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (show 0≤2*gppwSqrt from mul_nonneg (by norm_num) gppwSqrt_pos.le)
      linarith [gppwSqrt_le_two]
    · have h := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (show 0≤2*gppwSqrt from mul_nonneg (by norm_num) gppwSqrt_pos.le)
      linarith [gppwSqrt_le_two]⟩
lemma gppwAngle_cont : Continuous gppwAngle := by
  apply Continuous.subtype_mk
  fun_prop

def gppwRawMeasure : Measure ℝ := (volume.restrict (Set.Ioc 0 Real.pi)).withDensity
  (fun θ=>ENNReal.ofReal (gppwWeight θ))
lemma gppwRawMeasure_le : gppwRawMeasure ≤ volume.restrict (Set.Ioc 0 Real.pi) := by
  unfold gppwRawMeasure
  calc
    _ ≤ (volume.restrict (Set.Ioc 0 Real.pi)).withDensity (fun _=>1) := ?_
    _ = _ := withDensity_one
  apply withDensity_mono
  exact Eventually.of_forall (fun θ=>by simpa using ENNReal.ofReal_le_ofReal (gppwWeight_le_one θ))
instance : IsFiniteMeasure gppwRawMeasure := by
  constructor
  exact lt_of_le_of_lt (gppwRawMeasure_le _) (measure_lt_top _ _)

def gppwKestenMeasure : Measure gppwSpectrumInterval :=
  ENNReal.ofReal (1/gppwWeightMass) • Measure.map gppwAngle gppwRawMeasure
instance : IsFiniteMeasure gppwKestenMeasure := by
  unfold gppwKestenMeasure
  constructor
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply gppwAngle_cont.measurable MeasurableSet.univ]
  simp only [Set.preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma gppwKesten_integral (f:C(gppwSpectrumInterval,ℝ)) :
    (∫ x,f x ∂gppwKestenMeasure) =
      (∫ θ in (0:ℝ)..Real.pi,f (gppwAngle θ)*gppwWeight θ)/gppwWeightMass := by
  unfold gppwKestenMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by have := gppwWeightMass_pos; positivity),
    integral_map gppwAngle_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  unfold gppwRawMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (gppwWeight_cont.measurable.ennreal_ofReal) (Eventually.of_forall (fun θ => ENNReal.ofReal_lt_top)) ]
  simp only [ENNReal.toReal_ofReal (gppwWeight_nonneg _),smul_eq_mul]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,div_eq_mul_inv]
  have h : (∫ x in Set.Ioc 0 Real.pi,gppwWeight x*f (gppwAngle x)) =
    ∫ θ in Set.Ioc 0 Real.pi,f (gppwAngle θ)*gppwWeight θ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun _=>mul_comm _ _)
  rw [h]
  ring

lemma gppwKesten_moments (n:ℕ) :
    (∫ x,(gppwQ n).eval (x:ℝ) ∂gppwKestenMeasure) = if n=0 then 1 else 0 := by
  change (∫ x,(Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval (gppwQ n)) x ∂gppwKestenMeasure) = _
  rw [gppwKesten_integral]
  have h (θ:ℝ):
      (Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval (gppwQ n)) (gppwAngle θ)*gppwWeight θ =
      gppwSqrt^n*(gppwP n (Real.cos θ)*gppwWeight θ) := by
    change (gppwQ n).eval (2*gppwSqrt*Real.cos θ)*gppwWeight θ=_
    unfold gppwP
    field_simp [gppwSqrt_pos.ne']
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,gppwP_weight_moment]
  split_ifs with hn
  · subst n
    simp [gppwWeightMass_pos.ne']
  · simp

/-- Actual group trace of every real continuous spectral function,
identified against the explicitly constructed Kesten probability measure. -/
theorem gppw_actual_kesten (f:C(gppwSpectrumInterval,ℝ)) :
    (groupVectorTrace (gppwCFC f)).re =
      (∫ θ in (0:ℝ)..Real.pi,f (gppwAngle θ)*gppwWeight θ)/gppwWeightMass := by
  rw [gppw_trace_from_moments gppwKestenMeasure gppwKesten_moments,gppwKesten_integral]

#print axioms gppw_actual_kesten
end
end R407
