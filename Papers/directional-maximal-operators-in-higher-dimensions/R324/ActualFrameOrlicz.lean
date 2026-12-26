import R324.ActualCircleModular
import R324.ActualFrameResponse
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
variable {n:ℕ}

def frameBudget (Ω:Vec (n+2)→ℂ)(a:ℝ)(Q:O (n+2)):ℝ:=
  ∫z,Phi (‖Ω (frameDir n Q z)‖/a) ∂circleProb

lemma frameBudget_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω){a:ℝ}(ha:0<a):Measurable (frameBudget Ω a):=
  ((measurable_Phi_norm_div hm ha).comp frameDir_measurable).stronglyMeasurable.integral_prod_right'.measurable

lemma frameBudget_nonneg (Ω:Vec (n+2)→ℂ){a:ℝ}(ha:0<a)(Q:O (n+2)):0≤frameBudget Ω a Q:=
  integral_nonneg fun _=>Phi_nonneg (div_nonneg (norm_nonneg _) ha.le)

/-- The exact frame Orlicz cost from equation (6), with measurable finite
envelope, no unproved Fubini/normalization assumptions and true extended
Luxemburg modular. Bad null frames are excluded explicitly. -/
theorem frame_actual_orlicz_budget {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)
    {a:ℝ}(ha:0<a)(hMod:orliczModular (sphereLaw n) Ω a≤1):
    Integrable (frameBudget Ω a) (orthoHaar (n+2))∧
    (∫Q,frameBudget Ω a Q ∂orthoHaar (n+2))≤1 ∧
    (∀ᵐQ∂orthoHaar (n+2),Integrable (frameKernelComplex Ω Q) circleProb∧
      actualLuxNorm circleProb (frameKernelComplex Ω Q)≤2*a*max 1 (frameBudget Ω a Q))∧
    (∫Q,2*a*max 1 (frameBudget Ω a Q) ∂orthoHaar (n+2))≤4*a:=by
  have hFin:orliczModular (sphereLaw n) Ω a<⊤:=hMod.trans_lt ENNReal.one_lt_top
  have hΦI:=orliczModular_integrable hm ha hFin
  have hΩI:=orlicz_g_integrable hm ha hFin
  have hM:MeasurePreserving (fun p:O (n+2)×Circle=>frameDir n p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb) (sphereLaw n):=
    ⟨frameDir_measurable,actual_frame_marginal n⟩
  have hΦP:Integrable (fun p:O (n+2)×Circle=>Phi (‖Ω (frameDir n p.1 p.2)‖/a))
      ((orthoHaar (n+2)).prod circleProb):=(hM.integrable_comp hΦI.aestronglyMeasurable).mpr hΦI
  have hBI:Integrable (frameBudget Ω a) (orthoHaar (n+2)):=hΦP.integral_prod_left
  have hB: (∫Q,frameBudget Ω a Q ∂orthoHaar (n+2))≤1:=by
    unfold frameBudget
    rw [←integral_prod _ hΦP]
    have hEq: (∫p:O (n+2)×Circle,Phi (‖Ω (frameDir n p.1 p.2)‖/a) ∂(orthoHaar (n+2)).prod circleProb)=
        ∫w,Phi (‖Ω w‖/a) ∂sphereLaw n:=by
      rw [←hM.map_eq]
      exact (integral_map frameDir_measurable.aemeasurable (measurable_Phi_norm_div hm ha).aestronglyMeasurable).symm
    rw [hEq]
    rw [orliczModular_eq_of_integrable ha hΦI] at hMod
    exact ENNReal.ofReal_le_one.mp hMod
  refine ⟨hBI,hB,?_,?_⟩
  · filter_upwards [frame_angular_ae_integrable hΩI,hΦP.prod_right_ae] with Q hQ hΦ
    have hmQ:Measurable (fun z=>Ω (frameDir n Q z)):=(frame_angular_measurable hm).comp (measurable_const.prodMk measurable_id)
    obtain ⟨hI,hM'⟩:=circleKernel_actual_modular hmQ hQ ha hΦ (angleLaw n)
    refine ⟨circleKernel_integrable hmQ hQ _,?_⟩
    exact actualLuxNorm_bound_of_real_modular (by positivity:0<2*a) (frameBudget_nonneg Ω ha Q) hI hM'
  · have hB1:Integrable (fun Q=>1+frameBudget Ω a Q) (orthoHaar (n+2)):=(integrable_const _).add hBI
    have hI:Integrable (fun Q=>max 1 (frameBudget Ω a Q)) (orthoHaar (n+2)):=
      hB1.mono' (measurable_const.max (frameBudget_measurable hm ha)).aestronglyMeasurable
        (Eventually.of_forall fun Q=>by rw [Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]; 
                                          exact max_le (le_add_of_nonneg_right (frameBudget_nonneg Ω ha Q)) (le_add_of_nonneg_left zero_le_one))
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (integral_mono hI hB1 (fun Q=>max_le (le_add_of_nonneg_right (frameBudget_nonneg Ω ha Q)) (le_add_of_nonneg_left zero_le_one))) (by positivity)).trans
    rw [integral_add (integrable_const _) hBI,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hB (show 0≤2*a by positivity)]
end
end R324
