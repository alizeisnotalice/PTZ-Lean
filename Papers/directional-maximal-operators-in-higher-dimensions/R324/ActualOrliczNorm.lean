import R324.Orlicz
import R324.ActualCircleKernel
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section

def orliczModular {X:Type*}[MeasurableSpace X](μ:Measure X)(g:X→ℂ)(a:ℝ):ℝ≥0∞:=
  ∫⁻x,ENNReal.ofReal (Phi (‖g x‖/a)) ∂μ

def actualLuxNorm {X:Type*}[MeasurableSpace X](μ:Measure X)(g:X→ℂ):ℝ:=
  sInf {a:ℝ|0<a∧orliczModular μ g a≤1}

lemma actualLuxNorm_nonneg {X:Type*}[MeasurableSpace X](μ:Measure X)(g:X→ℂ):0≤actualLuxNorm μ g:=by
  apply Real.sInf_nonneg
  intro a ha
  exact ha.1.le

lemma actualLuxNorm_le {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}{a:ℝ}
    (ha:0<a)(h:orliczModular μ g a≤1):actualLuxNorm μ g≤a:=
  csInf_le ⟨0,fun b hb=>hb.1.le⟩ ⟨ha,h⟩

lemma orliczModular_anti {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}{a b:ℝ}
    (ha:0<a)(hab:a≤b):orliczModular μ g b≤orliczModular μ g a:=by
  unfold orliczModular
  apply lintegral_mono
  intro x
  exact ENNReal.ofReal_le_ofReal (Phi_le_Phi (div_nonneg (norm_nonneg _) (ha.le.trans hab))
    (div_le_div_of_nonneg_left (norm_nonneg _) ha hab))

lemma orliczModular_integrable {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}
    (hm:Measurable g){a:ℝ}(ha:0<a)(h:orliczModular μ g a<⊤):
    Integrable (fun x=>Phi (‖g x‖/a)) μ:=by
  have hm':Measurable (fun x=>Phi (‖g x‖/a)):=by
    have H:=continuous_PhiAbs.measurable.comp (hm.norm.div_const a)
    have he:(fun x=>PhiAbs (‖g x‖/a))=fun x=>Phi (‖g x‖/a):=funext fun x=>PhiAbs_eq_Phi (div_nonneg (norm_nonneg _) ha.le)
    rw [←he]
    exact H
  refine ⟨hm'.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral orliczModular at *
  simpa only [←ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (Phi_nonneg (div_nonneg (norm_nonneg _) ha.le))] using h

lemma orlicz_g_integrable {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}
    (hm:Measurable g){a:ℝ}(ha:0<a)(h:orliczModular μ g a<⊤):Integrable g μ:=by
  have hΦ:=orliczModular_integrable hm ha h
  apply (hΦ.const_mul a).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  calc
    ‖g x‖=a*(‖g x‖/a):=by field_simp
    _≤a*Phi (‖g x‖/a):=mul_le_mul_of_nonneg_left (le_Phi (div_nonneg (norm_nonneg _) ha.le)) ha.le

lemma orliczModular_eq_of_integrable {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}{a:ℝ}
    (ha:0<a)(hI:Integrable (fun x=>Phi (‖g x‖/a)) μ):
    orliczModular μ g a=ENNReal.ofReal (∫x,Phi (‖g x‖/a) ∂μ):=
  (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>Phi_nonneg (div_nonneg (norm_nonneg _) ha.le))).symm

lemma actualLuxNorm_bound_of_real_modular {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {g:X→ℂ}{a B:ℝ}(ha:0<a)(hB:0≤B)(hI:Integrable (fun x=>Phi (‖g x‖/a)) μ)
    (hMod:(∫x,Phi (‖g x‖/a) ∂μ)≤B):
    actualLuxNorm μ g≤a*max 1 B:=by
  by_cases h:B≤1
  · rw [max_eq_left h,mul_one]
    apply actualLuxNorm_le ha
    rw [orliczModular_eq_of_integrable ha hI]
    exact ENNReal.ofReal_le_one.mpr (hMod.trans h)
  · have hB':1<B:=lt_of_not_ge h
    have hP:0<a*B:=mul_pos ha (zero_lt_one.trans hB')
    rw [max_eq_right hB'.le]
    apply actualLuxNorm_le hP
    unfold orliczModular
    have hM:(∫⁻x,ENNReal.ofReal (Phi (‖g x‖/(a*B))) ∂μ)≤
        ∫⁻x,ENNReal.ofReal (Phi (‖g x‖/a)/B) ∂μ:=by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (Phi (‖g x‖/(a*B)))≤ENNReal.ofReal (Phi (‖g x‖/a)/B)
      rw [←div_div]
      exact ENNReal.ofReal_le_ofReal (Phi_div_le_div_Phi (div_nonneg (norm_nonneg _) ha.le) hB'.le)
    refine hM.trans ?_
    rw [←ofReal_integral_eq_lintegral_ofReal (hI.div_const B) (Eventually.of_forall fun x=>div_nonneg
      (Phi_nonneg (div_nonneg (norm_nonneg _) ha.le)) hB),integral_div]
    exact ENNReal.ofReal_le_one.mpr ((div_le_one (zero_lt_one.trans hB')).mpr hMod)
end
end R324
