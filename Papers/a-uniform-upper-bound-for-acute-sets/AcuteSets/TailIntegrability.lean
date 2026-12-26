import AcuteSets.NormalCharts

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem normalQ_exp_bound (s : ℝ) {a : ℝ} (ha : 0≤a) :
    normalQ s≤Real.exp (a^2/2-a*s) := by
  let μ := gaussianReal 0 1
  have hi := integrable_exp_mul_gaussianReal (μ:=0) (v:=1) a
  have hh := setIntegral_mono_on (integrableOn_const (μ:=μ) (s:=Ici s) (C:=Real.exp (a*s)))
    hi.integrableOn measurableSet_Ici
    (fun x hx=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha))
  rw [setIntegral_const,smul_eq_mul] at hh
  have h := hh.trans (setIntegral_le_integral hi (ae_of_all _ fun _=>(Real.exp_pos _).le))
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) a
  simp only [mgf,zero_mul,zero_add,NNReal.coe_one,one_mul] at hmgf
  rw [hmgf] at h
  change normalQ s*Real.exp (a*s)≤Real.exp (a^2/2) at h
  apply (le_div_iff₀ (Real.exp_pos _)).mpr at h
  rw [←Real.exp_sub] at h
  exact h

theorem normalQ_scaled_exp_integrable {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    IntegrableOn (fun s=>normalQ (s/t)*Real.exp s) (Ioi h) volume := by
  have hi := (integrableOn_exp_neg_Ioi h).const_mul (Real.exp (2*t^2))
  apply hi.mono' ((normalQ_measurable.comp (measurable_id.div_const t)).mul Real.continuous_exp.measurable).aestronglyMeasurable
  apply ae_of_all
  intro s
  change ‖normalQ (s/t)*Real.exp s‖≤Real.exp (2*t^2)*Real.exp (-s)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (normalQ_nonneg _) (Real.exp_pos _).le)]
  have h := normalQ_exp_bound (s/t) (a:=2*t) (by positivity)
  have he : (2*t)^2/2-2*t*(s/t)=2*t^2-2*s := by field_simp [ht.ne'];ring
  rw [he] at h
  calc
    _ ≤ Real.exp (2*t^2-2*s)*Real.exp s := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring

theorem normalQ_scaled_integrable {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    IntegrableOn (fun s=>normalQ (s/t)) (Ioi h) volume := by
  apply (normalQ_scaled_exp_integrable ht hh).mono' (normalQ_measurable.comp (measurable_id.div_const t)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖normalQ (s/t)‖≤normalQ (s/t)*Real.exp s
  rw [Real.norm_eq_abs,abs_of_nonneg (normalQ_nonneg _)]
  have hexp : 1≤Real.exp s := by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (hh.trans hs.le)
  exact le_mul_of_one_le_right (normalQ_nonneg _) hexp

theorem normalQ_scaled_s_integrable {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    IntegrableOn (fun s=>normalQ (s/t)*s) (Ioi h) volume := by
  apply (normalQ_scaled_exp_integrable ht hh).mono' ((normalQ_measurable.comp (measurable_id.div_const t)).mul measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖normalQ (s/t)*s‖≤normalQ (s/t)*Real.exp s
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (normalQ_nonneg _) (hh.trans hs.le))]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp s]) (normalQ_nonneg _)

def Qe (t s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (normalQ (s/t))

theorem Qe_measurable (t : ℝ) : Measurable (Qe t) :=
  (normalQ_measurable.comp (measurable_id.div_const t)).ennreal_ofReal

theorem Qe_scaled_finite {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    (∫⁻ s in Ioi h,Qe t s)≠∞ := by
  have hi := normalQ_scaled_integrable ht hh
  have hf := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hf
  simp_rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (normalQ_nonneg _)] at hf
  exact hf.ne

theorem Qe_exp_finite {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    (∫⁻ s in Ioi h,Qe t s*ENNReal.ofReal (Real.exp s))≠∞ := by
  have hi := normalQ_scaled_exp_integrable ht hh
  have hf := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hf
  simp only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (mul_nonneg (normalQ_nonneg _) (Real.exp_pos _).le)] at hf
  have he (s : ℝ) : Qe t s*ENNReal.ofReal (Real.exp s)=ENNReal.ofReal (normalQ (s/t)*Real.exp s) :=
    (ENNReal.ofReal_mul (normalQ_nonneg _)).symm
  simp_rw [he]
  exact hf.ne

end AcuteSets
