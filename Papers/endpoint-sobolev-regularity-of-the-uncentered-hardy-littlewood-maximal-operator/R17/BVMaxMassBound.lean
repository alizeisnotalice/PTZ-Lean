import R17.PolarMeasureDomination
import R136.BVAbsoluteValue
import R136.BVDifferencePolar
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]

lemma differencePolar_mass_le {u w:X d→ℝ}(hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u)(H:PolarGradient univ w):
    (differencePolar hu hw G H).mass≤G.mass+H.mass:=by
  let μ:=G.mass+H.mass
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  change μ.withDensity (fun x=>ENNReal.ofReal ‖differenceDensity G H x‖)≤μ
  nth_rw 2 [←withDensity_one (μ:=μ)]
  apply withDensity_mono
  filter_upwards [pullPolar_norm G μ hG,pullPolar_norm H μ hH,Measure.rnDeriv_lt_top G.mass μ,
    Measure.rnDeriv_lt_top H.mass μ,Measure.rnDeriv_add G.mass H.mass μ,Measure.rnDeriv_self μ] with x hx hy hxt hyt hsum hself
  have he:G.mass.rnDeriv μ x+H.mass.rnDeriv μ x=1:=hsum.symm.trans hself
  change ENNReal.ofReal ‖pullPolar G μ x-pullPolar H μ x‖≤1
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [hx,hy,ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hxt.ne,ENNReal.ofReal_toReal hyt.ne,he]

lemma polar_weighted_test {u:X d→ℝ}(G:PolarGradient univ u)
    (φ:X d→ℝ)(hφ:Continuous φ)(hK:HasCompactSupport φ)(v:X d):
    |∫x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass|≤‖v‖*(∫x,|φ x| ∂G.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [←Real.norm_eq_abs,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (polar_test_integrable G φ hφ hK v).norm ((hφ.integrable_of_hasCompactSupport hK).abs.const_mul _)
  filter_upwards [G.polar_unit] with x hx
  change ‖φ x*@inner ℝ _ _ (G.polar x) v‖≤‖v‖*|φ x|
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans_eq ?_) (abs_nonneg _)
  rw [hx,one_mul]

lemma actual_max_abs_identity (u w:ℝ):max u w=(u+w+|u-w|)/2:=by
  rcases le_total u w with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)];ring

/-- Actual variation of the maximum is dominated by both input
variations as measures (dimension factor is adequate here), directly
from weighted tests and the proven absolute-value chain rule. -/
theorem actualBV_max_mass_domination {u w:X d→ℝ}
    (hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u)(H:PolarGradient univ w)
    (K:PolarGradient univ (fun x=>max (u x) (w x))):
    K.mass≤ENNReal.ofReal (4*(d:ℝ)^2) • (G.mass+H.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  let D:=differencePolar hu hw G H
  letI:IsFiniteMeasure D.mass:=⟨D.finite⟩
  have hD:D.mass≤μ:=differencePolar_mass_le hu hw G H
  have he:4*(d:ℝ)^2=2*(d:ℝ)^2*2:=by ring
  rw [he]
  apply polar_measure_domination K μ (by norm_num:0≤(2:ℝ))
  intro φ hφ hK v
  rw [←K.ibp φ hφ hK (subset_univ _) v,abs_neg]
  let F:=fun x=>fderiv ℝ φ x v
  let U:=∫x,u x*F x
  let W:=∫x,w x*F x
  let Z:=∫x,|u x-w x| *F x
  have hU:Integrable (fun x=>u x*F x) volume:=local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v
  have hW:Integrable (fun x=>w x*F x) volume:=local_test_product_integrable hw φ (hφ.of_le (by norm_num)) hK v
  have hAbs:LocallyIntegrable (fun x=>|u x-w x|) volume:=by
    simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp ((hu.sub hw).locallyIntegrableOn univ).norm
  have hZ:Integrable (fun x=>|u x-w x| *F x) volume:=local_test_product_integrable hAbs φ (hφ.of_le (by norm_num)) hK v
  have h1:|U|≤‖v‖*(∫x,|φ x| ∂G.mass):=by
    rw [←abs_neg U,G.ibp φ hφ hK (subset_univ _) v]
    exact polar_weighted_test G φ hφ.continuous hK v
  have h2:|W|≤‖v‖*(∫x,|φ x| ∂H.mass):=by
    rw [←abs_neg W,H.ibp φ hφ hK (subset_univ _) v]
    exact polar_weighted_test H φ hφ.continuous hK v
  have h3:|Z|≤2*‖v‖*(∫x,|φ x| ∂μ):=
    (absolute_weighted_action (hu.sub hw) D φ hφ hK v).trans
      (mul_le_mul_of_nonneg_left (integral_mono_measure hD (Eventually.of_forall fun _=>abs_nonneg _)
        (hφ.continuous.integrable_of_hasCompactSupport hK).abs) (by positivity))
  have hInt:(∫x,|φ x| ∂μ)=(∫x,|φ x| ∂G.mass)+(∫x,|φ x| ∂H.mass):=
    integral_add_measure (hφ.continuous.integrable_of_hasCompactSupport hK).abs
      (hφ.continuous.integrable_of_hasCompactSupport hK).abs
  have hEq:(∫x,max (u x) (w x)*F x)=(U+W+Z)/2:=by
    have HH:∀x,max (u x) (w x)*F x=(u x*F x+w x*F x+|u x-w x| *F x)/2:=by
      intro x
      rw [actual_max_abs_identity]
      ring
    simp_rw [HH]
    rw [integral_div]
    change (∫x,((fun y=>u y*F y)+(fun y=>w y*F y)) x+|u x-w x| *F x)/2=(U+W+Z)/2
    rw [integral_add (hU.add hW) hZ]
    have hSum:=integral_add hU hW
    change (∫x,((fun y=>u y*F y)+(fun y=>w y*F y)) x)=U+W at hSum
    rw [hSum]
  change |∫x,max (u x) (w x)*F x|≤2*‖v‖*(∫x,|φ x| ∂μ)
  rw [hEq,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  have H3:=abs_add_le (U+W) Z
  have H12:=abs_add_le U W
  rw [hInt] at h3 ⊢
  have hp:0≤‖v‖*((∫x,|φ x| ∂G.mass)+(∫x,|φ x| ∂H.mass)):=mul_nonneg (norm_nonneg _)
    (add_nonneg (integral_nonneg fun _=>abs_nonneg _) (integral_nonneg fun _=>abs_nonneg _))
  linarith

end
end R17
