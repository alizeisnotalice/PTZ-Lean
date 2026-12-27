import Caloric.ActualGaussianGeneratorMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual small-time Gaussian generator. Second-order multivariable
Taylor with integral remainder, exact Wiener scaling, and dominated
convergence on the product of the unit-time Wiener probability space
and [0,1] control the limit. In fact only a bounded C² Hessian and a
bounded input are needed; the requested bounded-C³ assumptions imply
these. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric

def bgScaleDirection {n : ℕ} (h : ℝ≥0) (p : SpatialPath n) : OrdinaryST n :=
  bgGaussianSpatial p - √(h:ℝ) • physTimeDir n

theorem bgScaleDirection_formula {n : ℕ} (h : ℝ≥0) (p : SpatialPath n) :
    bgScaleDirection h p=(√(2:ℝ) • p 1,-√(h:ℝ)) := by
  simp [bgScaleDirection,bgGaussianSpatial,physTimeDir]

theorem bgScaleDirection_continuous (n : ℕ) :
    Continuous (fun hp : ℝ≥0×SpatialPath n=>bgScaleDirection hp.1 hp.2) := by
  unfold bgScaleDirection
  exact ((bgGaussianSpatial_continuous n).comp continuous_snd).sub
    (((Real.continuous_sqrt.comp NNReal.continuous_coe).comp continuous_fst).smul continuous_const)

@[simp] theorem bgScaleDirection_zero {n : ℕ} (p : SpatialPath n) :
    bgScaleDirection 0 p=bgGaussianSpatial p := by simp [bgScaleDirection]

theorem bgScaleDirection_normSq_bound {n : ℕ} {h : ℝ≥0} (hh : h≤1)
    (p : SpatialPath n) : ‖bgScaleDirection h p‖^2≤‖bgGaussianSpatial p‖^2+1 := by
  rw [bgScaleDirection_formula,Prod.norm_mk,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _),bgGaussianSpatial,Prod.norm_mk,norm_zero,
    max_eq_left (norm_nonneg _)]
  rcases le_total ‖√(2:ℝ) • p 1‖ √(h:ℝ) with hl | hr
  · rw [max_eq_right hl,Real.sq_sqrt (by positivity)]
    have hh' : (h:ℝ)≤1 := by exact_mod_cast hh
    nlinarith
  · rw [max_eq_left hr]
    linarith

/-- The scaled fixed unit-time path formulation is exactly the true
backwards heat trajectory, by genuine Wiener scaling. -/
theorem bgScaledExpectation_eq {n : ℕ} (w : OrdinaryST n→ℝ) (hw : Continuous w)
    (z : OrdinaryST n) {h : ℝ≥0} (hp : 0<h) :
    (∫ p,w (paraValue (trajectory .backward (paraMake z) p h))∂wienerMeasure n)=
      ∫ p,w (z+√(h:ℝ) • bgScaleDirection h p)∂wienerMeasure n := by
  let F (p : SpatialPath n) := w (z+√(h:ℝ) • bgScaleDirection h p)
  have hF : Measurable F := hw.measurable.comp
    ((continuous_const.add (((bgScaleDirection_continuous n).comp
      (continuous_const.prodMk continuous_id)).const_smul (√(h:ℝ)))).measurable)
  have hh : √(h:ℝ)≠0 := (Real.sqrt_pos.2 (show 0<(h:ℝ) from hp)).ne'
  have hcomp (p : SpatialPath n) :
      w (paraValue (trajectory .backward (paraMake z) p h))=F (spatialPathScale h p) := by
    congr 1
    rw [bgScaleDirection_formula]
    apply Prod.ext
    · change z.1+√(2:ℝ) • p h=
        z.1+√(h:ℝ) • (√(2:ℝ) • ((√(h:ℝ))⁻¹ • p (h*1)))
      rw [mul_one,smul_smul,smul_smul,show √(h:ℝ)*√(2:ℝ)*(√(h:ℝ))⁻¹=√(2:ℝ) by
        field_simp [hh]]
    · change z.2-(h:ℝ)=z.2+√(h:ℝ)*(-√(h:ℝ))
      nlinarith [Real.sq_sqrt (show 0≤(h:ℝ) from h.coe_nonneg)]
  simp_rw [hcomp]
  rw [←integral_map (spatialPathScale_measurable h).aemeasurable hF.aestronglyMeasurable,
    actual_wiener_scale (wienerLaw_actual n) hp.ne']

def bgRemainderIntegrand {n : ℕ} (w : OrdinaryST n→ℝ)
    (z : OrdinaryST n) (h : ℝ≥0) (p : SpatialPath n) (t : ℝ) : ℝ :=
  (1-t)*iteratedFDeriv ℝ 2 w
    (z+t • (√(h:ℝ) • bgScaleDirection h p)) (fun _=>bgScaleDirection h p)

theorem bgRemainderIntegrand_continuous {n : ℕ} {w : OrdinaryST n→ℝ}
    (hw : ContDiff ℝ 2 w) (z : OrdinaryST n) :
    Continuous (fun q : (ℝ≥0×SpatialPath n)×ℝ=>
      bgRemainderIntegrand w z q.1.1 q.1.2 q.2) := by
  have hH : Continuous (fun x=>fderiv ℝ (fderiv ℝ w) x) :=
    (hw.fderiv_right (m:=1) (by norm_num)).continuous_fderiv (by norm_num)
  have hb : Continuous (fun q : (ℝ≥0×SpatialPath n)×ℝ=>bgScaleDirection q.1.1 q.1.2) :=
    (bgScaleDirection_continuous n).comp continuous_fst
  have hS : Continuous (fun q : (ℝ≥0×SpatialPath n)×ℝ=>√(q.1.1:ℝ)) :=
    (Real.continuous_sqrt.comp NNReal.continuous_coe).comp continuous_fst.fst
  have hx : Continuous (fun q : (ℝ≥0×SpatialPath n)×ℝ=>
      z+q.2 • (√(q.1.1:ℝ) • bgScaleDirection q.1.1 q.1.2)) :=
    continuous_const.add (continuous_snd.smul (hS.smul hb))
  unfold bgRemainderIntegrand
  simp_rw [iteratedFDeriv_two_apply]
  exact (continuous_const.sub continuous_snd).mul (((hH.comp hx).clm_apply hb).clm_apply hb)

theorem bgRemainderIntegrand_norm_bound {n : ℕ} {w : OrdinaryST n→ℝ}
    {C : ℝ} (hC : 0≤C) (hH : ∀ z,‖iteratedFDeriv ℝ 2 w z‖≤C)
    (z : OrdinaryST n) {h : ℝ≥0} (hh : h≤1)
    (p : SpatialPath n) {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    ‖bgRemainderIntegrand w z h p t‖≤C*(‖bgGaussianSpatial p‖^2+1) := by
  let b := bgScaleDirection h p
  let q := z+t • (√(h:ℝ) • b)
  have hprod := (iteratedFDeriv ℝ 2 w q).le_opNorm (fun _=>b)
  have h2 : ‖iteratedFDeriv ℝ 2 w q (fun _=>b)‖≤C*‖b‖^2 := by
    calc
      _≤‖iteratedFDeriv ℝ 2 w q‖*‖b‖^2 := by simpa using hprod
      _≤C*‖b‖^2 := mul_le_mul_of_nonneg_right (hH q) (sq_nonneg _)
  have ht1 : ‖1-t‖≤1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.2])];linarith [ht.1]
  calc
    _=‖1-t‖*‖iteratedFDeriv ℝ 2 w q (fun _=>b)‖ := by simp [bgRemainderIntegrand,q,b,norm_mul]
    _≤1*(C*‖b‖^2) := mul_le_mul ht1 h2 (norm_nonneg _) zero_le_one
    _≤C*(‖bgGaussianSpatial p‖^2+1) := by
      have H := mul_le_mul_of_nonneg_left (bgScaleDirection_normSq_bound hh p) hC
      simpa only [one_mul,b] using H

def bgTimeIntegralMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsFiniteMeasure bgTimeIntegralMeasure := by
  unfold bgTimeIntegralMeasure
  infer_instance

/-- The Taylor integral product is actually integrable under a uniform
Hessian bound, because the genuine Gaussian displacement has finite
second moment. -/
theorem bgRemainderIntegrand_integrable {n : ℕ} {w : OrdinaryST n→ℝ}
    (hw : ContDiff ℝ 2 w) {C : ℝ} (hC : 0≤C)
    (hH : ∀ z,‖iteratedFDeriv ℝ 2 w z‖≤C)
    (z : OrdinaryST n) {h : ℝ≥0} (hh : h≤1) :
    Integrable (fun q : SpatialPath n×ℝ=>bgRemainderIntegrand w z h q.1 q.2)
      ((wienerMeasure n).prod bgTimeIntegralMeasure) := by
  have hInt : Integrable (fun p : SpatialPath n=>C*(‖bgGaussianSpatial p‖^2+1))
      (wienerMeasure n) :=
    ((bgGaussianSpatial_normSq_integrable n).add (integrable_const 1)).const_mul C
  apply (hInt.comp_fst bgTimeIntegralMeasure).mono'
  · exact ((bgRemainderIntegrand_continuous hw z).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).aestronglyMeasurable
  · have hAe : ∀ᵐ q∂(wienerMeasure n).prod bgTimeIntegralMeasure,q.2∈Ioc (0:ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
        (ae_of_all _ fun _=>ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hAe] with q hq
    exact bgRemainderIntegrand_norm_bound hC hH z hh q.1 hq

theorem bgRemainderIntegrand_mean_limit {n : ℕ} {w : OrdinaryST n→ℝ}
    (hw : ContDiff ℝ 2 w) {C : ℝ} (hC : 0≤C)
    (hH : ∀ z,‖iteratedFDeriv ℝ 2 w z‖≤C)
    (z : OrdinaryST n) :
    Tendsto (fun h : ℝ≥0=>∫ q : SpatialPath n×ℝ,
      bgRemainderIntegrand w z h q.1 q.2∂(wienerMeasure n).prod bgTimeIntegralMeasure)
      (𝓝[Ioi (0:ℝ≥0)] 0)
      (𝓝 (∫ q : SpatialPath n×ℝ,
        bgRemainderIntegrand w z 0 q.1 q.2∂(wienerMeasure n).prod bgTimeIntegralMeasure)) := by
  let P := (wienerMeasure n).prod bgTimeIntegralMeasure
  have hC' : Integrable (fun p : SpatialPath n=>C*(‖bgGaussianSpatial p‖^2+1))
      (wienerMeasure n) :=
    ((bgGaussianSpatial_normSq_integrable n).add (integrable_const 1)).const_mul C
  apply tendsto_integral_filter_of_dominated_convergence
    (fun q : SpatialPath n×ℝ=>C*(‖bgGaussianSpatial q.1‖^2+1))
  · exact Eventually.of_forall (fun h=>((bgRemainderIntegrand_continuous hw z).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).aestronglyMeasurable)
  · have hs0 : ∀ᶠ h : ℝ≥0 in 𝓝 (0:ℝ≥0),h<1 :=
      Iio_mem_nhds (by norm_num)
    have hs : ∀ᶠ h : ℝ≥0 in 𝓝[Ioi (0:ℝ≥0)] 0,h≤1 :=
      (hs0.mono (fun h hh=>hh.le)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hs] with h hh
    have hAe : ∀ᵐ q∂P,q.2∈Ioc (0:ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
        (ae_of_all _ fun _=>ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hAe] with q hq
    exact bgRemainderIntegrand_norm_bound hC hH z hh q.1 hq
  · exact hC'.comp_fst bgTimeIntegralMeasure
  · exact ae_of_all _ fun q=>((bgRemainderIntegrand_continuous hw z).comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds

/-- The limit of the exact Taylor integral is one half the physical
Gaussian Hessian expectation, hence the ordinary spatial Laplacian. -/
theorem bgRemainderIntegrand_zero_mean {n : ℕ} {w : OrdinaryST n→ℝ}
    (hw : ContDiff ℝ 2 w) (z : OrdinaryST n) :
    (∫ q : SpatialPath n×ℝ,bgRemainderIntegrand w z 0 q.1 q.2
      ∂(wienerMeasure n).prod bgTimeIntegralMeasure)=physLap w z := by
  have he : (fun q : SpatialPath n×ℝ=>bgRemainderIntegrand w z 0 q.1 q.2)=
      fun q=>iteratedFDeriv ℝ 2 w z (fun _=>bgGaussianSpatial q.1)*(1-q.2) := by
    funext q
    simp [bgRemainderIntegrand,mul_comm]
  rw [he,integral_prod_mul
    (fun p : SpatialPath n=>iteratedFDeriv ℝ 2 w z (fun _=>bgGaussianSpatial p))
    (fun t : ℝ=>1-t),bgGaussianSpatial_hessian_mean hw]
  have hhalf : (∫ t : ℝ,1-t∂bgTimeIntegralMeasure)=1/2 := by
    change (∫ t in Ioc (0:ℝ) 1,1-t)=1/2
    rw [←intervalIntegral.integral_of_le zero_le_one]
    have h1 : IntervalIntegrable (fun _ : ℝ=>(1:ℝ)) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t : ℝ=>t) volume 0 1 := continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const,integral_id]
    norm_num
  rw [hhalf]
  ring

#print axioms bgScaledExpectation_eq
#print axioms bgRemainderIntegrand_mean_limit
#print axioms bgRemainderIntegrand_zero_mean

end Caloric.Actual
