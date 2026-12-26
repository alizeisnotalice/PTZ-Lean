import R324.ActualFramePath
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
variable {n:ℕ}
lemma actualModular_bound_of_real_modular {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {g:X→ℂ}{a B:ℝ}(ha:0<a)(hB:0≤B)(hI:Integrable (fun x=>Phi (‖g x‖/a)) μ)
    (hMod:(∫x,Phi (‖g x‖/a) ∂μ)≤B):
    orliczModular μ g (a*max 1 B)≤1:=by
  by_cases h:B≤1
  · rw [max_eq_left h,mul_one,orliczModular_eq_of_integrable ha hI]
    exact ENNReal.ofReal_le_one.mpr (hMod.trans h)
  · have hB':1<B:=lt_of_not_ge h
    have hP:0<a*B:=mul_pos ha (zero_lt_one.trans hB')
    rw [max_eq_right hB'.le]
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

def frameScale (Ω:Vec (n+2)→ℂ)(a:ℝ)(Q:O (n+2)):ℝ:=2*a*max 1 (frameBudget Ω a Q)

lemma frameScale_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω){a:ℝ}(ha:0<a):
    Measurable (frameScale Ω a):=measurable_const.mul (measurable_const.max (frameBudget_measurable hm ha))

lemma frameScale_pos (Ω:Vec (n+2)→ℂ){a:ℝ}(ha:0<a)(Q:O (n+2)):0<frameScale Ω a Q:=
  mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))

theorem frameScale_admissible_ae {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)
    {a:ℝ}(ha:0<a)(hMod:orliczModular (sphereLaw n) Ω a≤1):
    ∀ᵐQ∂orthoHaar (n+2),orliczModular circleProb (frameKernelComplex Ω Q) (frameScale Ω a Q)≤1:=by
  have hFin:orliczModular (sphereLaw n) Ω a<⊤:=hMod.trans_lt ENNReal.one_lt_top
  have hΦI:=orliczModular_integrable hm ha hFin
  have hΩI:=orlicz_g_integrable hm ha hFin
  have hM:MeasurePreserving (fun p:O (n+2)×Circle=>frameDir n p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb) (sphereLaw n):=
    ⟨frameDir_measurable,actual_frame_marginal n⟩
  have hΦP:Integrable (fun p:O (n+2)×Circle=>Phi (‖Ω (frameDir n p.1 p.2)‖/a))
      ((orthoHaar (n+2)).prod circleProb):=(hM.integrable_comp hΦI.aestronglyMeasurable).mpr hΦI
  filter_upwards [frame_angular_ae_integrable hΩI,hΦP.prod_right_ae] with Q hQ hΦ
  have hmQ:Measurable (fun z=>Ω (frameDir n Q z)):=(frame_angular_measurable hm).comp (measurable_const.prodMk measurable_id)
  obtain ⟨hI,hM'⟩:=circleKernel_actual_modular hmQ hQ ha hΦ (angleLaw n)
  exact actualModular_bound_of_real_modular (by positivity:0<2*a) (frameBudget_nonneg Ω ha Q) hI hM'

lemma frameScale_integrable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω){a:ℝ}(ha:0<a)
    (hMod:orliczModular (sphereLaw n) Ω a≤1):Integrable (frameScale Ω a) (orthoHaar (n+2)):=by
  have hI:Integrable (frameBudget Ω a) (orthoHaar (n+2)):=(frame_actual_orlicz_budget hm ha hMod).1
  have hB:Integrable (fun Q=>1+frameBudget Ω a Q) (orthoHaar (n+2)):=(integrable_const _).add hI
  have hM:Integrable (fun Q=>max 1 (frameBudget Ω a Q)) (orthoHaar (n+2)):=
    hB.mono' (measurable_const.max (frameBudget_measurable hm ha)).aestronglyMeasurable
      (Eventually.of_forall fun Q=>by rw [Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))];
                                        exact max_le (le_add_of_nonneg_right (frameBudget_nonneg Ω ha Q)) (le_add_of_nonneg_left zero_le_one))
  exact hM.const_mul _
end
end R324
