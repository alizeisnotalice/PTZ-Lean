import Caloric.ActualL8CouplingConstants

/-! Scalar stationary-visit receiver separate from the high-dependency
physical proof. There is no underlying spatial or clock kernel
unfolding in this integral arithmetic. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Real Function intervalIntegral
set_option maxHeartbeats 900000

lemma actual_inverseSqrtCharge_integral {b ξ:ℝ}(hb:0 < b)(hξ:0≤ξ):
    (∫⁻h in Ioo (0:ℝ) 1,ENNReal.ofReal (256*ξ*(h^(-1/2:ℝ)+1/b)))=
      ENNReal.ofReal (256*ξ*(2+1/b)):=by
  have hI:IntegrableOn (fun h:ℝ=>h^(-1/2:ℝ)) (Ioo 0 1):=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
      (intervalIntegrable_rpow' (by norm_num :(-1:ℝ)< -1/2))
  have hC:IntegrableOn (fun _:ℝ=>(1/b:ℝ)) (Ioo 0 1):=integrable_const _
  have hF:IntegrableOn (fun h:ℝ=>256*ξ*(h^(-1/2:ℝ)+1/b)) (Ioo 0 1):=(hI.add hC).const_mul (256*ξ)
  have hPos:∀ᵐh∂(volume:Measure ℝ).restrict (Ioo (0:ℝ) 1),0≤256*ξ*(h^(-1/2:ℝ)+1/b):=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with h hh
    exact mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg hh.1.le _) (by positivity))
  rw [←ofReal_integral_eq_lintegral_ofReal hF hPos,actual_L8_gap_integral hb hξ]

def sourceGapVisitCost (b ξ h:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (256*ξ*(h^(-1/2:ℝ)+1/b))

lemma sourceGapVisitCost_measurable (b ξ:ℝ):Measurable (sourceGapVisitCost b ξ):=by
  have hp:Measurable (fun h:ℝ=>h^(-1/2:ℝ)):=by fun_prop
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (hp.add measurable_const))

/-- Abstract integral step, with only the already separately proved
stationary occupation estimate as premise. -/
theorem actual_gap_visit_average_scalar {W:Type*}[MeasurableSpace W](Q:Measure W)
    (U F:W→ℝ≥0∞)(hF:Measurable F)
    {b ξ:ℝ}(hb:0<b)(hξ:0≤ξ)
    (hU:∀w,U w≤2*F w)
    (hBound:(∫⁻w,F w∂Q)≤(2/27:ℝ≥0∞)*∫⁻h in Ioo (0:ℝ) 1,sourceGapVisitCost b ξ h):
    (∫⁻w,U w∂Q)≤ENNReal.ofReal (2048*ξ/26*(2+1/b)):=by
  have hI:(∫⁻h in Ioo (0:ℝ) 1,sourceGapVisitCost b ξ h)=
      ENNReal.ofReal (256*ξ*(2+1/b)):=actual_inverseSqrtCharge_integral hb hξ
  have hC:(2:ℝ≥0∞)*((2/27:ℝ≥0∞)*ENNReal.ofReal (256*ξ*(2+1/b)))≤
      ENNReal.ofReal (2048*ξ/26*(2+1/b)):=by
    rw [show (2/27:ℝ≥0∞)=ENNReal.ofReal (2/27:ℝ) by norm_num [ENNReal.ofReal_div_of_pos],
      show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2/27),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    rw [←mul_assoc]
    exact ENNReal.ofReal_le_ofReal (actual_L8_b2_margin hb hξ)
  calc
    _≤∫⁻w,2*F w∂Q:=lintegral_mono hU
    _=2*(∫⁻w,F w∂Q):=lintegral_const_mul _ hF
    _≤2*((2/27:ℝ≥0∞)*ENNReal.ofReal (256*ξ*(2+1/b))):=by
      rw [←hI]
      exact mul_le_mul_right hBound 2
    _≤_:=hC

end Caloric.Actual
