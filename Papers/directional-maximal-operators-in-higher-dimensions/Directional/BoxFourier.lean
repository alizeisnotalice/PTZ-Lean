import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=⟨by simp⟩

def cube1D (R:ℝ):Set ℝ := Ioo (-R) R

lemma cube1D_mass {R:ℝ} (hR:0<R):volume (cube1D R)=ENNReal.ofReal (2*R):=by
  unfold cube1D
  rw [Real.volume_Ioo]
  congr 1
  ring

/-- True normalized Lebesgue probability on the real interval (-R,R).
For nonpositive R the arbitrary probability extension is irrelevant at
atTop. -/
def boxCoordinate (R:ℝ):Measure ℝ :=
  if 0<R then (volume (cube1D R))⁻¹ • volume.restrict (cube1D R) else Measure.dirac 0

instance boxCoordinate_probability (R:ℝ):IsProbabilityMeasure (boxCoordinate R):=by
  classical
  unfold boxCoordinate
  split_ifs with hR
  · refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      ENNReal.inv_mul_cancel]
    · rw [cube1D_mass hR];exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    · rw [cube1D_mass hR];exact ENNReal.ofReal_ne_top
  · infer_instance

def actualBox (d:ℕ) (R:ℝ) : Set (Fin d→ℝ) :=
  Set.pi univ (fun _=>cube1D R)

def boxLaw (d:ℕ) (R:ℝ):Measure (Fin d→ℝ):=
  Measure.pi (fun _=>boxCoordinate R)

instance boxLaw_probability (d:ℕ)(R:ℝ):IsProbabilityMeasure (boxLaw d R):=by
  unfold boxLaw
  infer_instance

lemma actualBox_volume {d:ℕ} {R:ℝ} (hR:0<R):
    volume (actualBox d R)=ENNReal.ofReal (2*R)^d:=by
  unfold actualBox
  rw [volume_pi,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,cube1D_mass hR]

theorem actualBoxLaw_eq {d:ℕ} {R:ℝ} (hR:0<R):
    boxLaw d R=(volume (actualBox d R))⁻¹ • volume.restrict (actualBox d R):=by
  unfold boxLaw boxCoordinate
  rw [if_pos hR,actualBox_volume hR,volume_pi,actualBox,Measure.restrict_pi_pi]
  letI : IsProbabilityMeasure ((volume (cube1D R))⁻¹ • volume.restrict (cube1D R)) := by
    simpa [boxCoordinate,hR] using boxCoordinate_probability R
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,cube1D_mass hR,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.inv_pow]

def osc (a t:ℝ):ℂ := Complex.exp ((a*t:ℝ)*Complex.I)

lemma osc_norm (a t:ℝ):‖osc a t‖=1:=by
  simp [osc,Complex.norm_exp,Complex.mul_re]

def boxAvgOsc (a R:ℝ):ℂ := ∫ t,osc a t ∂boxCoordinate R

lemma boxAvgOsc_norm (a R:ℝ):‖boxAvgOsc a R‖≤1:=by
  unfold boxAvgOsc
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _=>le_of_eq (osc_norm _ _))).trans_eq
    (by simp [measureReal_def])

lemma boxAvgOsc_zero (R:ℝ):boxAvgOsc 0 R=1:=by
  simp [boxAvgOsc,osc]

/-- Exact one-dimensional Fourier integral, actual normalized Lebesgue
not an assumed oscillatory estimate. -/
lemma boxAvgOsc_formula {a R:ℝ} (ha:a≠0) (hR:0<R):
    boxAvgOsc a R=(Real.sin (R*a)/(R*a):ℝ):=by
  unfold boxAvgOsc boxCoordinate
  rw [if_pos hR,integral_smul_measure,cube1D_mass hR]
  unfold cube1D
  rw [←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le (by linarith : -R≤R)]
  simp only [osc,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (show 0≤2*R by positivity),Complex.real_smul]
  change _=_
  have H:(∫ t in -R..R,Complex.exp ((a*t:ℝ)*Complex.I))=
    (a:ℂ)⁻¹*(∫ t in -(R*a)..R*a,Complex.exp ((t:ℝ)*Complex.I)):=by
    rw [intervalIntegral.integral_comp_mul_left (f:=fun t:ℝ=>Complex.exp ((t:ℝ)*Complex.I)) ha]
    simp only [Complex.real_smul,Complex.ofReal_inv]
    congr 2 <;> ring
  rw [H,integral_exp_mul_I_eq_sin]
  push_cast
  field_simp [ha,hR.ne'] <;> ring

theorem actual_boxAvgOsc_tendsto {a:ℝ} (ha:a≠0):
    Tendsto (boxAvgOsc a) atTop (𝓝 0):=by
  apply (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have h0:Tendsto (fun R:ℝ=>(1/|a|)/R) atTop (𝓝 0):=by
    have H:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using H.const_mul (1/|a|)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun R=>norm_nonneg _)) ?_ h0
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [boxAvgOsc_formula ha hR,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hR]
  have hden:0<R*|a|:=mul_pos hR (abs_pos.mpr ha)
  calc _≤1/(R*|a|):=div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden.le
       _=_:=by field_simp [hR.ne',abs_ne_zero.mpr ha] <;> ring

def phaseLinearMap {I:Type*} [Fintype I] {d:ℕ} (a:I→ℝ) (ξ:I→Fin d→ℝ)
    (x:ℝ) (y:Fin d→ℝ) : UnitAddTorus I :=
    fun v=>((a v*x+∑ j,ξ v j*y j:ℝ):UnitAddCircle)

lemma phaseLinearMap_continuous {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (x:ℝ):Continuous (phaseLinearMap a ξ x):=by
  apply continuous_pi
  intro v
  exact (AddCircle.continuous_mk' (1:ℝ)).comp
    (continuous_const.add (continuous_finset_sum _ fun j _=>continuous_const.mul (continuous_apply j)))

def phasePush {I:Type*} [Fintype I] {d:ℕ} (a:I→ℝ) (ξ:I→Fin d→ℝ) (x R:ℝ):
    ProbabilityMeasure (UnitAddTorus I):=
  ⟨(boxLaw d R).map (phaseLinearMap a ξ x), (isProbabilityMeasure_map
    (phaseLinearMap_continuous a ξ x).aemeasurable)⟩

def torusHaar {I:Type*} [Fintype I] : ProbabilityMeasure (UnitAddTorus I):=
  ⟨Measure.pi (fun _=>(volume:Measure UnitAddCircle)),by infer_instance⟩

lemma phaseFourier_point {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (x:ℝ) (k:I→ℤ) (y:Fin d→ℝ):
    UnitAddTorus.mFourier k (phaseLinearMap a ξ x y)=
      osc (2*Real.pi*∑ v,(k v:ℝ)*a v) x *
      ∏ j,osc (2*Real.pi*∑ v,(k v:ℝ)*ξ v j) (y j):=by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,phaseLinearMap,UnitAddCircle,
    fourier_coe_apply,Complex.ofReal_one,div_one,osc]
  rw [←Complex.exp_sum,←Complex.exp_sum,←Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro v hv
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro v hv
    ring

/-- Actual product Fourier integral of the true pushed-forward
Lebesgue cube law. The oscillatory factors are exact. -/
theorem actual_phaseFourier_average {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (x R:ℝ) (k:I→ℤ):
    (∫ U,UnitAddTorus.mFourier k U ∂(phasePush a ξ x R).toMeasure)=
      osc (2*Real.pi*∑ v,(k v:ℝ)*a v) x *
      ∏ j,boxAvgOsc (2*Real.pi*∑ v,(k v:ℝ)*ξ v j) R:=by
  change (∫ U,UnitAddTorus.mFourier k U ∂(boxLaw d R).map (phaseLinearMap a ξ x))=_
  rw [integral_map (phaseLinearMap_continuous a ξ x).aemeasurable
    (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable]
  simp_rw [phaseFourier_point]
  rw [integral_const_mul]
  unfold boxLaw boxAvgOsc
  rw [integral_fintype_prod_eq_prod]

end
end Directional
