import Caloric.ActualGaussianGeneratorTaylor

/-! Actual backwards Brownian free-step generator:
( E[w(x+sqrt(2)B_h,t-h)] - w(x,t) ) / h
tends to the ordinary heat defect Delta_x w - partial_t w. All terms
refer to the genuine canonical path law. No differentiability or
moment theorem about the desired limit is assumed. Source-only
candidate until actual kernel verification. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric

/-- Exact pointwise first- and second-order factors of a single
scaled Brownian displacement, with the Taylor integral unchanged. -/
theorem bgScaledTaylor_identity {n : ℕ} {w : OrdinaryST n→ℝ}
    (hw : ContDiff ℝ 2 w) (z : OrdinaryST n) (h : ℝ≥0)
    (p : SpatialPath n) :
    w (z+√(h:ℝ) • bgScaleDirection h p) =
      w z + (√(h:ℝ)*fderiv ℝ w z (bgGaussianSpatial p) -
        (h:ℝ)*ordinaryPartial (physTimeDir n) w z) +
      (h:ℝ)*(∫ t in 0..1,bgRemainderIntegrand w z h p t) := by
  let b := bgScaleDirection h p
  let v := √(h:ℝ) • b
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (f:=w) (x:=z) (y:=v) (n:=1)
    (fun t _=>hw.contDiffAt (x:=z+t • v))
  have hTaylor' : w (z+v)=w z+fderiv ℝ w z v+
      ∫ t in 0..1,(1-t)*iteratedFDeriv ℝ 2 w (z+t • v) (fun _=>v) := by
    simpa [Finset.sum_range_succ,iteratedFDeriv_zero_apply,iteratedFDeriv_one_apply,smul_eq_mul]
      using hTaylor
  have hv : fderiv ℝ w z v =
      √(h:ℝ)*fderiv ℝ w z (bgGaussianSpatial p) -
        (h:ℝ)*ordinaryPartial (physTimeDir n) w z := by
    unfold v b bgScaleDirection ordinaryPartial
    simp only [map_smul,map_sub,smul_eq_mul]
    have hs : √(h:ℝ)*√(h:ℝ)=(h:ℝ) := Real.mul_self_sqrt h.coe_nonneg
    calc
      _=√(h:ℝ)*fderiv ℝ w z (bgGaussianSpatial p) -
        (√(h:ℝ)*√(h:ℝ))*fderiv ℝ w z (physTimeDir n) := by ring
      _=_ := by rw [hs]
  have he (t : ℝ) :
      (1-t)*iteratedFDeriv ℝ 2 w (z+t • v) (fun _=>v)=
        (h:ℝ)*bgRemainderIntegrand w z h p t := by
    simp only [iteratedFDeriv_two_apply,bgRemainderIntegrand]
    change (1-t)*fderiv ℝ (fderiv ℝ w) (z+t • v) (√(h:ℝ) • b) (√(h:ℝ) • b)=
      (h:ℝ)*((1-t)*fderiv ℝ (fderiv ℝ w) (z+t • v) b b)
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hs : √(h:ℝ)*√(h:ℝ)=(h:ℝ) := Real.mul_self_sqrt h.coe_nonneg
    calc
      _=(√(h:ℝ)*√(h:ℝ))*((1-t)*fderiv ℝ (fderiv ℝ w) (z+t • v) b b) := by ring
      _=_ := by rw [hs]
  change w (z+v)=_
  rw [hTaylor',hv]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]

/-- Exact averaged difference quotient for 0<h≤1. The apparent
order-√h term cancels by the actual centered Gaussian first moment,
and the remaining term is the genuine product Taylor remainder. -/
theorem bgGaussian_generator_quotient {n : ℕ} {w : OrdinaryST n→ℝ}
    (hw : ContDiff ℝ 2 w) {C : ℝ} (hC : 0≤C)
    (hH : ∀ z,‖iteratedFDeriv ℝ 2 w z‖≤C)
    (z : OrdinaryST n) {h : ℝ≥0} (hp : 0<h) (hh : h≤1) :
    (((∫ p,w (paraValue (trajectory .backward (paraMake z) p h))
      ∂wienerMeasure n)-w z)/(h:ℝ)) =
      -(ordinaryPartial (physTimeDir n) w z)+
        ∫ q : SpatialPath n×ℝ,bgRemainderIntegrand w z h q.1 q.2
          ∂(wienerMeasure n).prod bgTimeIntegralMeasure := by
  rw [bgScaledExpectation_eq w hw.continuous z hp]
  let R (p : SpatialPath n) : ℝ :=
    ∫ t,bgRemainderIntegrand w z h p t∂bgTimeIntegralMeasure
  let A (p : SpatialPath n) := √(h:ℝ)*fderiv ℝ w z (bgGaussianSpatial p)
  let a := ordinaryPartial (physTimeDir n) w z
  have hRi : Integrable R (wienerMeasure n) :=
    (bgRemainderIntegrand_integrable hw hC hH z hh).integral_prod_left
  have hAi : Integrable A (wienerMeasure n) :=
    ((fderiv ℝ w z).integrable_comp (bgGaussianSpatial_integrable n)).const_mul _
  have hB : Integrable (fun p : SpatialPath n=>A p-(h:ℝ)*a) (wienerMeasure n) :=
    hAi.sub (integrable_const _)
  have hS : Integrable (fun p : SpatialPath n=>w z+(A p-(h:ℝ)*a)) (wienerMeasure n) :=
    (integrable_const _).add hB
  have he (p : SpatialPath n) :
      w (z+√(h:ℝ) • bgScaleDirection h p)=w z+(A p-(h:ℝ)*a)+(h:ℝ)*R p := by
    rw [bgScaledTaylor_identity hw,intervalIntegral.integral_of_le zero_le_one]
    rfl
  simp_rw [he]
  rw [integral_add hS (hRi.const_mul _),
    integral_add (integrable_const _) hB,
    integral_sub hAi (integrable_const _),integral_const_mul]
  simp only [integral_const]
  rw [bgGaussianSpatial_linear_mean]
  rw [integral_const_mul (h:ℝ) R]
  have hProd := integral_prod (fun q : SpatialPath n×ℝ=>bgRemainderIntegrand w z h q.1 q.2)
    (bgRemainderIntegrand_integrable hw hC hH z hh)
  change (∫ q : SpatialPath n×ℝ,bgRemainderIntegrand w z h q.1 q.2
      ∂(wienerMeasure n).prod bgTimeIntegralMeasure)=
        ∫ p,R p∂wienerMeasure n at hProd
  rw [←hProd]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,mul_zero]
  have hp' : (h:ℝ)≠0 := (show 0<(h:ℝ) from hp).ne'
  field_simp [hp']
  ring

/-- Genuine p=2 Gaussian generator limit, actually on the one-sided
filter h>0, h→0. The assumptions are slightly weaker than the bounded
C³ input needed by the mollification proof. -/
theorem bg_gaussian_generator_C2 {n : ℕ} {w : OrdinaryST n→ℝ}
    (hw : ContDiff ℝ 2 w) {C : ℝ} (hC : 0≤C)
    (hH : ∀ z,‖iteratedFDeriv ℝ 2 w z‖≤C)
    (z : OrdinaryST n) :
    Tendsto (fun h : ℝ≥0=>
      ((∫ p,w (paraValue (trajectory .backward (paraMake z) p h))∂wienerMeasure n)-w z)/(h:ℝ))
      (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 (physDefect w z)) := by
  have hL := bgRemainderIntegrand_mean_limit hw hC hH z
  rw [bgRemainderIntegrand_zero_mean hw] at hL
  have htconst : Tendsto (fun _ : ℝ≥0=>-(ordinaryPartial (physTimeDir n) w z))
      (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 (-(ordinaryPartial (physTimeDir n) w z))) :=
    tendsto_const_nhds
  have hL' : Tendsto (fun h : ℝ≥0=>-(ordinaryPartial (physTimeDir n) w z) +
      ∫ q : SpatialPath n×ℝ,bgRemainderIntegrand w z h q.1 q.2
        ∂(wienerMeasure n).prod bgTimeIntegralMeasure)
      (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 (physDefect w z)) := by
    simpa only [physDefect,sub_eq_add_neg,add_comm] using
      htconst.add hL
  have hp : ∀ᶠ h : ℝ≥0 in 𝓝[Ioi (0:ℝ≥0)] 0,0<h :=
    self_mem_nhdsWithin
  have hh0 : ∀ᶠ h : ℝ≥0 in 𝓝 (0:ℝ≥0),h<1 := Iio_mem_nhds (by norm_num)
  have hh : ∀ᶠ h : ℝ≥0 in 𝓝[Ioi (0:ℝ≥0)] 0,h≤1 :=
    (hh0.mono (fun h hh=>hh.le)).filter_mono nhdsWithin_le_nhds
  apply hL'.congr'
  filter_upwards [hp,hh] with h hp hh
  exact (bgGaussian_generator_quotient hw hC hH z hp hh).symm

/-- Requested bounded-C³ smooth input version. The limit itself only
uses two derivatives. Each actual bound on iterated derivatives is
quantified globally and may depend on w and the derivative order. -/
theorem bg_gaussian_generator {n : ℕ} {w : OrdinaryST n→ℝ}
    (hw : ContDiff ℝ 3 w)
    (hBound : ∀ k : ℕ,k≤3→∃ C:ℝ,∀ z,‖iteratedFDeriv ℝ k w z‖≤C)
    (z : OrdinaryST n) :
    Tendsto (fun h : ℝ≥0=>
      ((∫ p,w (paraValue (trajectory .backward (paraMake z) p h))∂wienerMeasure n)-w z)/(h:ℝ))
      (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 (physDefect w z)) := by
  obtain ⟨C,hC⟩:=hBound 2 (by norm_num)
  exact bg_gaussian_generator_C2 (hw.of_le (by norm_num)) (C:=max C 0)
    (le_max_right _ _) (fun z=>(hC z).trans (le_max_left _ _)) z

#print axioms bgScaledTaylor_identity
#print axioms bgGaussian_generator_quotient
#print axioms bg_gaussian_generator_C2
#print axioms bg_gaussian_generator

end Caloric.Actual
