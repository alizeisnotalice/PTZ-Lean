import Caloric.ActualJWAffinePerron

/-! Actual bounded exit law under an arbitrary complex affine
similarity. This does not use a stochastic time-change axiom;
the verified analytic PWB uniqueness gives exact measure equality.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex

theorem jwAffine_preimage_bounded {D:Set ℂ}
    (hB:Bornology.IsBounded D)(a b:ℂ)(hb:b≠0):
    Bornology.IsBounded ((jwAffineHomeo a b hb) ⁻¹' D):=by
  obtain ⟨R,hR,hDR⟩:=hB.exists_pos_norm_lt
  have hBn:0<‖b‖:=norm_pos_iff.mpr hb
  apply (isBounded_ball (x:=(0:ℂ)) (r:=(R+‖a‖)/‖b‖)).subset
  intro z hz
  rw [mem_ball,dist_zero_right,lt_div_iff₀ hBn]
  have hNorm:‖b‖*‖z‖=‖jwAffineHomeo a b hb z-a‖:=by
    rw [jwAffine_apply,show a+b*z-a=b*z by ring,norm_mul]
  rw [mul_comm,hNorm]
  calc
    _≤‖jwAffineHomeo a b hb z‖+‖a‖:=norm_sub_le _ _
    _<_:=add_lt_add_of_lt_of_le (hDR _ hz) le_rfl

theorem jwComplexExit_affine_actual {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(a b:ℂ)(hb:b≠0){z:ℂ}
    (hz:jwAffineHomeo a b hb z∈D):
    Measure.map (jwAffineHomeo a b hb) (jwComplexExit ((jwAffineHomeo a b hb) ⁻¹' D) z)=
      jwComplexExit D (jwAffineHomeo a b hb z):=by
  let T:=jwAffineHomeo a b hb
  let E:=T ⁻¹' D
  have hE:IsOpen E:=hD.preimage T.continuous
  have hEB:Bornology.IsBounded E:=jwAffine_preimage_bounded hB a b hb
  have hzE:z∈E:=hz
  letI:=jwComplexExit_bounded_probability hD hB (T z)
  letI:=jwComplexExit_bounded_probability hE hEB z
  haveI:IsFiniteMeasure (Measure.map T (jwComplexExit E z)):=inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g:ℂ→ᵇℝ:=f.compContinuous ⟨T,T.continuous⟩
  have h:=jwAffine_PerronUpper (D:=D) a b hb f z
  change complexPerronUpper D f (T z)=complexPerronUpper E g z at h
  rw [(actual_complex_PWB_resolutive hD hB f hz).1,
    (actual_complex_PWB_resolutive hE hEB g hzE).1] at h
  have he:=EReal.coe_eq_coe_iff.mp h
  change (∫w,f w∂jwComplexExit D (T z))=∫w,g w∂jwComplexExit E z at he
  rw [MeasureTheory.integral_map T.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact he.symm

end Caloric.Actual
